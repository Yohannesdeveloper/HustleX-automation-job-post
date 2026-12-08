import asyncio
import difflib
import hashlib
import inspect
import json
import logging
import mimetypes
import os
import re
import sqlite3
import sys
import tempfile
import time
import urllib.error
import urllib.request
import uuid
from typing import List, Optional, Tuple, Union

from dotenv import load_dotenv
from telethon import TelegramClient, events, functions, utils
from telethon.errors import FloodWaitError
from telethon.tl.types import MessageMediaWebPage

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s [%(levelname)s] %(message)s",
    datefmt="%Y-%m-%d %H:%M:%S",
    handlers=[
        logging.StreamHandler(),
        logging.FileHandler("bot.log", encoding="utf-8"),
    ],
)
logger = logging.getLogger("telegram_reposter")


def parse_channel_id(value: str) -> Union[int, str]:
    """Convert numeric channel IDs to int, leaving usernames/links as strings."""
    cleaned = value.strip()
    if cleaned.lstrip("-").isdigit():
        return int(cleaned)
    return cleaned


def load_config() -> dict:
    """Load and validate configuration from .env."""
    load_dotenv(override=True)

    api_id_raw = os.getenv("API_ID", "").strip()
    api_hash = os.getenv("API_HASH", "").strip()
    source_raw = os.getenv("SOURCE_CHANNELS", "").strip()
    target_raw = os.getenv("TARGET_CHANNEL", "").strip()

    if not api_id_raw.isdigit() or not api_hash or api_hash == "your_api_hash_here":
        logger.error("Missing or invalid API_ID / API_HASH in .env. See README.md for setup.")
        sys.exit(1)

    if not source_raw or not target_raw:
        logger.error("SOURCE_CHANNELS and TARGET_CHANNEL must be set in .env.")
        sys.exit(1)

    source_channels: List[Union[int, str]] = [
        parse_channel_id(ch) for ch in source_raw.split(",") if ch.strip()
    ]
    target_channel = parse_channel_id(target_raw)

    keywords_raw = os.getenv("JOB_KEYWORDS", "").strip()
    keywords = [kw.strip().lower() for kw in keywords_raw.split(",") if kw.strip()]

    return {
        "api_id": int(api_id_raw),
        "api_hash": api_hash,
        "session_name": os.getenv("SESSION_NAME", "hustlex_reposter").strip() or "hustlex_reposter",
        "source_channels": source_channels,
        "target_channel": target_channel,
        "keywords": keywords,
        "custom_footer": os.getenv("CUSTOM_FOOTER", "").strip(),
        "dedup_db": os.getenv("DEDUP_DB", "seen_jobs.db").strip() or "seen_jobs.db",
        "dedup_days": int(os.getenv("DEDUP_DAYS", "30").strip() or "30"),
        "dedup_similarity": float(os.getenv("DEDUP_SIMILARITY", "0.85").strip() or "0.85"),
        "filter_jobs_only": os.getenv("FILTER_JOBS_ONLY", "true").strip().lower()
        in ("1", "true", "yes", "on"),
        "min_job_text_length": int(os.getenv("MIN_JOB_TEXT_LENGTH", "40").strip() or "40"),
        "bot_token": os.getenv("BOT_TOKEN", "").strip(),
    }


_JOB_STRONG_SIGNALS = (
    "vacancy",
    "vacancies",
    "we are hiring",
    "we're hiring",
    "now hiring",
    "job title",
    "job description",
    "job type",
    "how to apply",
    "send your cv",
    "submit your cv",
    "send cv",
    "qualifications",
    "responsibilities",
    "requirements",
    "application deadline",
    "years of experience",
)

_JOB_GENERAL_SIGNALS = (
    "hiring",
    "job",
    "position",
    "role",
    "apply",
    "applicant",
    "resume",
    "cv",
    "salary",
    "compensation",
    "deadline",
    "experience",
    "full-time",
    "full time",
    "part-time",
    "part time",
    "remote",
    "hybrid",
    "onsite",
    "on-site",
    "internship",
    "intern",
    "freelance",
    "contract",
    "bachelor",
    "degree",
    "diploma",
    "location",
    "company",
)

_AD_BLOCK_SIGNALS = (
    "sponsored",
    "advertisement",
    "paid promotion",
    "paid partnership",
    "dm for promo",
    "for promotion",
    "giveaway",
    "betting",
    "casino",
    "forex signal",
    "crypto signal",
    "airdrop",
    "% off",
    "discount",
    "buy now",
    "order now",
    "limited offer",
    "enroll now",
    "masterclass",
    "webinar",
)


def is_job_post(text: str, min_length: int = 40) -> Tuple[bool, str]:
    """Return (True, reason) if text looks like a real job post rather than an ad or poster."""
    cleaned = _WHITESPACE_RE.sub(" ", text or "").strip()
    if len(cleaned) < min_length:
        return False, f"text too short ({len(cleaned)} chars < {min_length})"

    lowered = cleaned.lower()
    ad_hits = [sig for sig in _AD_BLOCK_SIGNALS if sig in lowered]
    strong_hits = [sig for sig in _JOB_STRONG_SIGNALS if sig in lowered]
    general_hits = [sig for sig in _JOB_GENERAL_SIGNALS if sig in lowered]
    total_job_signals = len(set(strong_hits + general_hits))

    if ad_hits and len(strong_hits) == 0:
        return False, f"matched ad signal ({ad_hits[0]})"

    if ad_hits and total_job_signals < 3:
        return False, f"likely ad/promo ({ad_hits[0]})"

    if strong_hits or total_job_signals >= 2:
        return True, "job signals matched"

    return False, "insufficient job signals"


_MENTION_OR_TME_RE = re.compile(r"(?:https?://)?t\.me/\S+|@\w+", re.IGNORECASE)
_WHITESPACE_RE = re.compile(r"\s+")


def normalize_for_dedup(text: str) -> str:
    """Normalize job text by removing channel mentions/links and collapsing whitespace."""
    cleaned = _MENTION_OR_TME_RE.sub(" ", text or "")
    return _WHITESPACE_RE.sub(" ", cleaned).strip().lower()


def extract_media_keys(messages) -> List[str]:
    """Extract stable Telegram media identifiers for media-only deduplication."""
    keys: List[str] = []
    for m in messages:
        media = getattr(m, "media", None)
        if media is None:
            continue
        photo = getattr(media, "photo", None)
        if photo is not None and getattr(photo, "id", None) is not None:
            keys.append(f"photo:{photo.id}")
            continue
        doc = getattr(media, "document", None)
        if doc is not None and getattr(doc, "id", None) is not None:
            keys.append(f"doc:{doc.id}")
    return keys


class JobDeduplicator:
    """Persistent SQLite-backed deduplicator for exact, near-duplicate, and media posts."""

    def __init__(self, db_path: str, max_age_days: int = 30, similarity_threshold: float = 0.85):
        self.db_path = db_path
        self.max_age_days = max_age_days
        self.similarity_threshold = similarity_threshold
        self.conn = sqlite3.connect(self.db_path)
        self._init_schema()
        self.prune()

    def _init_schema(self) -> None:
        with self.conn:
            self.conn.execute(
                "CREATE TABLE IF NOT EXISTS seen_jobs ("
                "text_hash TEXT PRIMARY KEY, "
                "norm_text TEXT NOT NULL, "
                "created_at REAL NOT NULL)"
            )
            self.conn.execute(
                "CREATE INDEX IF NOT EXISTS idx_seen_jobs_created ON seen_jobs(created_at)"
            )
            self.conn.execute(
                "CREATE TABLE IF NOT EXISTS seen_media ("
                "media_key TEXT PRIMARY KEY, "
                "created_at REAL NOT NULL)"
            )

    def prune(self) -> None:
        cutoff = time.time() - (self.max_age_days * 86400)
        with self.conn:
            self.conn.execute("DELETE FROM seen_jobs WHERE created_at < ?", (cutoff,))
            self.conn.execute("DELETE FROM seen_media WHERE created_at < ?", (cutoff,))

    def is_duplicate(self, raw_text: str, media_keys: List[str]) -> Tuple[bool, str]:
        """Return (True, reason) if this post matches a previously reposted job."""
        norm = normalize_for_dedup(raw_text)
        if norm:
            text_hash = hashlib.sha256(norm.encode("utf-8")).hexdigest()
            row = self.conn.execute(
                "SELECT 1 FROM seen_jobs WHERE text_hash = ?", (text_hash,)
            ).fetchone()
            if row is not None:
                return True, "exact text match"

            if len(norm) >= 40:
                recent = self.conn.execute(
                    "SELECT norm_text FROM seen_jobs ORDER BY created_at DESC LIMIT 300"
                ).fetchall()
                for (prev_text,) in recent:
                    if len(prev_text) < 40:
                        continue
                    ratio = difflib.SequenceMatcher(None, norm, prev_text).ratio()
                    if ratio >= self.similarity_threshold:
                        return True, f"similar text ({ratio:.0%})"
        elif media_keys:
            placeholders = ",".join("?" for _ in media_keys)
            row = self.conn.execute(
                f"SELECT 1 FROM seen_media WHERE media_key IN ({placeholders}) LIMIT 1",
                media_keys,
            ).fetchone()
            if row is not None:
                return True, "duplicate media"

        return False, ""

    def mark_seen(self, raw_text: str, media_keys: List[str]) -> None:
        """Record a reposted job in SQLite so future duplicates are skipped."""
        now = time.time()
        norm = normalize_for_dedup(raw_text)
        with self.conn:
            if norm:
                text_hash = hashlib.sha256(norm.encode("utf-8")).hexdigest()
                self.conn.execute(
                    "INSERT OR IGNORE INTO seen_jobs (text_hash, norm_text, created_at) VALUES (?, ?, ?)",
                    (text_hash, norm, now),
                )
            for key in media_keys:
                self.conn.execute(
                    "INSERT OR IGNORE INTO seen_media (media_key, created_at) VALUES (?, ?)",
                    (key, now),
                )

    def close(self) -> None:
        self.conn.close()


def matches_keywords(text: str, keywords: List[str]) -> bool:
    """Return True if no keywords are configured or if any keyword appears in text."""
    if not keywords:
        return True
    lowered = (text or "").lower()
    return any(kw in lowered for kw in keywords)


def build_text_and_entities(
    message_text: str, entities, custom_footer: str, max_length: int = 4096
):
    """Append optional custom footer at the bottom while preserving formatting entities."""
    body = (message_text or "").rstrip()
    if not custom_footer:
        return body[:max_length], entities

    suffix = f"\n\n{custom_footer}" if body else custom_footer
    if len(body) + len(suffix) > max_length:
        allowed_body = max(0, max_length - len(suffix) - 3)
        body = (body[:allowed_body].rstrip() + "...") if allowed_body > 0 else ""
        if entities:
            entities = [
                ent
                for ent in entities
                if getattr(ent, "offset", 0) + getattr(ent, "length", 0) <= len(body)
            ]
        suffix = f"\n\n{custom_footer}" if body else custom_footer

    text = f"{body}{suffix}"
    return text, entities


async def send_with_retry(coro_factory, max_retries: int = 3):
    """Execute a Telegram send operation, retrying on rate-limits and transient network errors."""
    for attempt in range(max_retries + 1):
        try:
            return await coro_factory()
        except FloodWaitError as exc:
            if attempt >= max_retries:
                raise
            logger.warning("Rate-limited by Telegram. Waiting %s seconds...", exc.seconds)
            await asyncio.sleep(exc.seconds + 1)
        except (urllib.error.URLError, ConnectionError, TimeoutError) as exc:
            if attempt >= max_retries:
                raise
            delay = 2 ** attempt
            logger.warning(
                "Transient network error (%s). Retrying in %s seconds (%d/%d)...",
                exc,
                delay,
                attempt + 1,
                max_retries,
            )
            await asyncio.sleep(delay)


def extract_apply_buttons(messages, source_channels: List[Union[int, str]]):
    """Extract inline URL buttons (e.g. Apply Now) while skipping channel-promo buttons."""
    promo_words = ("join", "subscribe", "follow", "advertise", "promo", "share")
    source_handles = {
        str(ch).lstrip("@").lower()
        for ch in source_channels
        if isinstance(ch, str) and ch.strip()
    }

    rows = []
    for m in messages:
        markup = getattr(m, "reply_markup", None)
        markup_rows = getattr(markup, "rows", None)
        if not markup_rows:
            continue
        for row in markup_rows:
            row_buttons = []
            for btn in getattr(row, "buttons", ()):
                url = getattr(btn, "url", None) or getattr(
                    getattr(btn, "type", None), "url", None
                )
                if not url:
                    continue
                btn_text = getattr(btn, "text", "") or ""
                btn_text_lower = btn_text.lower()
                url_lower = url.lower()
                if any(word in btn_text_lower for word in promo_words):
                    continue
                if any(f"t.me/{handle}" in url_lower for handle in source_handles):
                    continue
                row_buttons.append({"text": btn_text, "url": url})
            if row_buttons:
                rows.append(row_buttons)
    return rows or None


_TELETHON_ENTITY_MAP = {
    "MessageEntityBold": "bold",
    "MessageEntityItalic": "italic",
    "MessageEntityUnderline": "underline",
    "MessageEntityStrike": "strikethrough",
    "MessageEntitySpoiler": "spoiler",
    "MessageEntityCode": "code",
    "MessageEntityPre": "pre",
    "MessageEntityTextUrl": "text_link",
    "MessageEntityUrl": "url",
    "MessageEntityMention": "mention",
    "MessageEntityHashtag": "hashtag",
    "MessageEntityCashtag": "cashtag",
    "MessageEntityBotCommand": "bot_command",
    "MessageEntityEmail": "email",
    "MessageEntityPhone": "phone_number",
    "MessageEntityBlockquote": "blockquote",
}


def telethon_entities_to_bot_api(entities) -> List[dict]:
    """Convert Telethon message entities to Telegram Bot API MessageEntity dicts."""
    if not entities:
        return []
    result: List[dict] = []
    for ent in entities:
        ent_type = _TELETHON_ENTITY_MAP.get(type(ent).__name__)
        if not ent_type:
            continue
        item = {
            "type": ent_type,
            "offset": ent.offset,
            "length": ent.length,
        }
        if ent_type == "text_link" and getattr(ent, "url", None):
            item["url"] = ent.url
        elif ent_type == "pre" and getattr(ent, "language", None):
            item["language"] = ent.language
        result.append(item)
    return result


class TelegramBotPoster:
    """Posts messages, media, and inline URL buttons via Telegram's Bot HTTP API."""

    def __init__(self, token: str):
        self.base_url = f"https://api.telegram.org/bot{token}"

    def _request_sync(self, method: str, data: dict, files: Optional[dict] = None) -> dict:
        url = f"{self.base_url}/{method}"
        if not files:
            body = json.dumps(data).encode("utf-8")
            headers = {"Content-Type": "application/json"}
        else:
            boundary = f"----HustleXBoundary{uuid.uuid4().hex}"
            parts: List[bytes] = []
            for key, val in data.items():
                encoded_val = val if isinstance(val, str) else json.dumps(val)
                parts.append(
                    f"--{boundary}\r\n"
                    f'Content-Disposition: form-data; name="{key}"\r\n\r\n'
                    f"{encoded_val}\r\n".encode("utf-8")
                )
            for field_name, file_path in files.items():
                filename = os.path.basename(file_path)
                ctype = mimetypes.guess_type(filename)[0] or "application/octet-stream"
                with open(file_path, "rb") as fh:
                    file_bytes = fh.read()
                parts.append(
                    f"--{boundary}\r\n"
                    f'Content-Disposition: form-data; name="{field_name}"; filename="{filename}"\r\n'
                    f"Content-Type: {ctype}\r\n\r\n".encode("utf-8")
                    + file_bytes
                    + b"\r\n"
                )
            parts.append(f"--{boundary}--\r\n".encode("utf-8"))
            body = b"".join(parts)
            headers = {"Content-Type": f"multipart/form-data; boundary={boundary}"}

        req = urllib.request.Request(url, data=body, headers=headers, method="POST")
        direct_opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
        try:
            try:
                with urllib.request.urlopen(req, timeout=60) as resp:
                    return json.loads(resp.read().decode("utf-8"))
            except urllib.error.HTTPError:
                raise
            except (urllib.error.URLError, ConnectionError, TimeoutError):
                # Fallback to direct connection in case a Windows/env proxy drops CONNECT tunnels
                with direct_opener.open(req, timeout=60) as resp:
                    return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            err_body = exc.read().decode("utf-8", errors="replace")
            try:
                err_json = json.loads(err_body)
            except Exception:
                err_json = {"description": err_body}
            if exc.code == 429:
                retry_after = err_json.get("parameters", {}).get("retry_after", 5)
                raise FloodWaitError(request=None, capture=int(retry_after))
            raise RuntimeError(
                f"Bot API {method} failed ({exc.code}): {err_json.get('description', err_body)}"
            ) from exc

    async def _call(self, method: str, data: dict, files: Optional[dict] = None) -> dict:
        return await send_with_retry(
            lambda: asyncio.to_thread(self._request_sync, method, data, files)
        )

    async def get_me(self) -> dict:
        res = await self._call("getMe", {})
        return res.get("result", {})

    async def send_message(
        self,
        chat_id: Union[int, str],
        text: str,
        entities=None,
        link_preview: bool = True,
        buttons=None,
    ) -> None:
        payload: dict = {
            "chat_id": chat_id,
            "text": text,
        }
        bot_entities = telethon_entities_to_bot_api(entities)
        if bot_entities:
            payload["entities"] = bot_entities
        if not link_preview:
            payload["link_preview_options"] = {"is_disabled": True}
        if buttons:
            payload["reply_markup"] = {"inline_keyboard": buttons}
        await self._call("sendMessage", payload)

    async def send_media(
        self,
        chat_id: Union[int, str],
        file_paths: List[str],
        caption: str = "",
        entities=None,
        buttons=None,
    ) -> None:
        bot_entities = telethon_entities_to_bot_api(entities)
        if len(file_paths) == 1:
            path = file_paths[0]
            ext = os.path.splitext(path)[1].lower()
            if ext in (".jpg", ".jpeg", ".png", ".webp"):
                method, field = "sendPhoto", "photo"
            elif ext in (".mp4", ".mov", ".m4v"):
                method, field = "sendVideo", "video"
            else:
                method, field = "sendDocument", "document"
            payload: dict = {"chat_id": str(chat_id)}
            if caption:
                payload["caption"] = caption
            if bot_entities:
                payload["caption_entities"] = bot_entities
            if buttons:
                payload["reply_markup"] = {"inline_keyboard": buttons}
            await self._call(method, payload, files={field: path})
            return

        media_items = []
        files_map = {}
        for idx, path in enumerate(file_paths[:10]):
            key = f"file{idx}"
            files_map[key] = path
            ext = os.path.splitext(path)[1].lower()
            media_type = "video" if ext in (".mp4", ".mov", ".m4v") else (
                "photo" if ext in (".jpg", ".jpeg", ".png", ".webp") else "document"
            )
            item: dict = {"type": media_type, "media": f"attach://{key}"}
            if idx == 0 and caption:
                item["caption"] = caption
                if bot_entities:
                    item["caption_entities"] = bot_entities
            media_items.append(item)

        await self._call(
            "sendMediaGroup",
            {"chat_id": str(chat_id), "media": media_items},
            files=files_map,
        )


def format_source_label(event) -> str:
    """Return a readable channel label (e.g. @username or chat title) for logs."""
    chat = getattr(event, "chat", None)
    username = getattr(chat, "username", None)
    if username:
        return f"@{username}"
    title = getattr(chat, "title", None)
    if title:
        return title
    chat_id = getattr(event, "chat_id", None)
    return str(chat_id) if chat_id is not None else "unknown"


async def main() -> None:
    cfg = load_config()
    dedup = JobDeduplicator(
        db_path=cfg["dedup_db"],
        max_age_days=cfg["dedup_days"],
        similarity_threshold=cfg["dedup_similarity"],
    )
    dedup_lock = asyncio.Lock()
    last_seen_msg_id: dict[int, int] = {}
    processed_msg_keys: set[tuple[int, int]] = set()
    client = TelegramClient(cfg["session_name"], cfg["api_id"], cfg["api_hash"])
    bot_poster = TelegramBotPoster(cfg["bot_token"]) if cfg["bot_token"] else None

    async def send_media_via_poster(media_messages, caption: str, entities, buttons=None) -> None:
        if bot_poster is None:
            files = [m.media for m in media_messages if m.media is not None]
            file_arg = files[0] if len(files) == 1 else files
            await send_with_retry(
                lambda: client.send_file(
                    cfg["target_channel"],
                    file=file_arg,
                    caption=caption,
                    formatting_entities=entities,
                )
            )
            return

        with tempfile.TemporaryDirectory() as tmpdir:
            downloaded = []
            for m in media_messages:
                path = await client.download_media(m, file=tmpdir)
                if path:
                    downloaded.append(path)
            if not downloaded:
                return
            await bot_poster.send_media(
                cfg["target_channel"],
                downloaded,
                caption=caption,
                entities=entities,
                buttons=buttons,
            )

    async def repost_if_unique(raw_text: str, media_keys: List[str], label: str, send_fn) -> None:
        async with dedup_lock:
            is_dup, reason = dedup.is_duplicate(raw_text, media_keys)
            if is_dup:
                logger.info("Skipped duplicate %s (%s).", label, reason)
                return
            await send_fn()
            dedup.mark_seen(raw_text, media_keys)
            logger.info("Reposted %s -> %s", label, cfg["target_channel"])

    async def process_single_message(msg, chat_id: Optional[int], source_label: str) -> None:
        if msg.grouped_id is not None:
            return
        if chat_id is not None:
            key = (chat_id, msg.id)
            if key in processed_msg_keys:
                return
            processed_msg_keys.add(key)
            if msg.id > last_seen_msg_id.get(chat_id, 0):
                last_seen_msg_id[chat_id] = msg.id

        if not matches_keywords(msg.raw_text, cfg["keywords"]):
            logger.info("Skipped message %s from %s (did not match JOB_KEYWORDS).", msg.id, source_label)
            return

        if cfg["filter_jobs_only"]:
            is_job, reason = is_job_post(msg.raw_text or "", cfg["min_job_text_length"])
            if not is_job:
                logger.info("Skipped non-job message %s from %s (%s).", msg.id, source_label, reason)
                return

        has_sendable_media = msg.media is not None and not isinstance(
            msg.media, MessageMediaWebPage
        )
        text, entities = build_text_and_entities(
            msg.message,
            msg.entities,
            cfg["custom_footer"],
            max_length=1024 if has_sendable_media else 4096,
        )
        if not has_sendable_media and not text:
            logger.info("Skipped empty message %s from %s.", msg.id, source_label)
            return

        buttons = (
            extract_apply_buttons([msg], cfg["source_channels"])
            if bot_poster is not None
            else None
        )

        async def _send():
            if has_sendable_media:
                await send_media_via_poster([msg], text, entities, buttons=buttons)
            elif bot_poster is not None:
                await bot_poster.send_message(
                    cfg["target_channel"],
                    text=text,
                    entities=entities,
                    link_preview=isinstance(msg.media, MessageMediaWebPage),
                    buttons=buttons,
                )
            else:
                await send_with_retry(
                    lambda: client.send_message(
                        cfg["target_channel"],
                        message=text,
                        formatting_entities=entities,
                        link_preview=isinstance(msg.media, MessageMediaWebPage),
                    )
                )

        try:
            await repost_if_unique(
                msg.raw_text or "",
                extract_media_keys([msg]) if has_sendable_media else [],
                f"message {msg.id} from {source_label}",
                _send,
            )
        except Exception as exc:
            logger.exception("Failed to repost message %s from %s: %s", msg.id, source_label, exc)

    @client.on(events.NewMessage(chats=cfg["source_channels"]))
    async def handle_new_message(event):
        await process_single_message(
            event.message,
            getattr(event, "chat_id", None),
            format_source_label(event),
        )

    @client.on(events.Album(chats=cfg["source_channels"]))
    async def handle_album(event):
        messages = event.messages
        combined_text = " ".join(m.raw_text or "" for m in messages)
        if not matches_keywords(combined_text, cfg["keywords"]):
            logger.info("Skipped album (did not match JOB_KEYWORDS).")
            return

        if cfg["filter_jobs_only"]:
            is_job, reason = is_job_post(combined_text, cfg["min_job_text_length"])
            if not is_job:
                logger.info("Skipped non-job album (%s).", reason)
                return

        caption_msg = next((m for m in messages if m.message), messages[0])
        text, entities = build_text_and_entities(
            caption_msg.message,
            caption_msg.entities,
            cfg["custom_footer"],
            max_length=1024,
        )
        files = [m.media for m in messages if m.media is not None]
        if not files:
            return

        buttons = (
            extract_apply_buttons(messages, cfg["source_channels"])
            if bot_poster is not None
            else None
        )

        async def _send():
            await send_media_via_poster(messages, text, entities, buttons=buttons)

        source_label = format_source_label(event)
        try:
            await repost_if_unique(
                combined_text,
                extract_media_keys(messages),
                f"album ({len(files)} items) from {source_label}",
                _send,
            )
        except Exception as exc:
            logger.exception("Failed to repost album from %s: %s", source_label, exc)

    start_res = client.start()
    if inspect.isawaitable(start_res):
        await start_res
    me = await client.get_me()
    logger.info("Logged in as %s (@%s)", me.first_name, me.username or "no_username")

    if bot_poster is not None:
        try:
            bot_me = await bot_poster.get_me()
            logger.info(
                "Posting via bot @%s",
                bot_me.get("username") or bot_me.get("first_name", "bot"),
            )
        except Exception as exc:
            logger.warning("Bot API startup check failed (%s); will still attempt Bot API posts.", exc)
    logger.info("Watching: %s", cfg["source_channels"])
    logger.info("Posting to: %s", cfg["target_channel"])
    logger.info(
        "Deduplication enabled (db=%s, window=%d days, similarity=%.0f%%)",
        cfg["dedup_db"],
        cfg["dedup_days"],
        cfg["dedup_similarity"] * 100,
    )
    logger.info(
        "Job-only filter: %s (min_length=%d)",
        "enabled" if cfg["filter_jobs_only"] else "disabled",
        cfg["min_job_text_length"],
    )
    if cfg["keywords"]:
        logger.info("Filtering by keywords: %s", cfg["keywords"])
    watched_entities: List[Tuple[int, str, object]] = []
    for ch in cfg["source_channels"]:
        try:
            entity = await client.get_entity(ch)
            chat_id = utils.get_peer_id(entity)
            label = f"@{entity.username}" if getattr(entity, "username", None) else str(ch)
            latest = await client.get_messages(entity, limit=1)
            last_seen_msg_id[chat_id] = latest[0].id if latest else 0
            watched_entities.append((chat_id, label, entity))
        except Exception as exc:
            logger.warning("Could not pre-sync channel %s: %s", ch, exc)

    async def keepalive_loop() -> None:
        while True:
            await asyncio.sleep(25)
            try:
                await client(functions.updates.GetStateRequest())
            except asyncio.CancelledError:
                raise
            except Exception as exc:
                logger.debug("Keepalive ping failed: %s", exc)

    async def poll_channels_loop() -> None:
        if not watched_entities:
            return
        while True:
            for chat_id, label, entity in watched_entities:
                await asyncio.sleep(1.0)
                try:
                    prev_id = last_seen_msg_id.get(chat_id, 0)
                    recent = await client.get_messages(entity, limit=3)
                    new_msgs = [m for m in reversed(recent) if m.id > prev_id]
                    for m in new_msgs:
                        if m.id > last_seen_msg_id.get(chat_id, 0):
                            last_seen_msg_id[chat_id] = m.id
                        await process_single_message(m, chat_id, label)
                except asyncio.CancelledError:
                    raise
                except Exception as exc:
                    logger.debug("Fallback poll failed for %s: %s", label, exc)

    logger.info("Listening for new job posts (real-time + fast poll)... Press Ctrl+C to stop.")

    keepalive_task = asyncio.create_task(keepalive_loop())
    poll_task = asyncio.create_task(poll_channels_loop())
    try:
        await client.run_until_disconnected()
    finally:
        keepalive_task.cancel()
        poll_task.cancel()
        await asyncio.gather(keepalive_task, poll_task, return_exceptions=True)
        dedup.close()


if __name__ == "__main__":
    try:
        asyncio.run(main())
    except KeyboardInterrupt:
        logger.info("Stopped by user.")
