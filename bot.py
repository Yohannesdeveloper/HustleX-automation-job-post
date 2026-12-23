import asyncio
import difflib
import email
import hashlib
import html
import imaplib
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
import urllib.parse
import urllib.request
import uuid
from html.parser import HTMLParser
from typing import List, Optional, Tuple, Union

from dotenv import load_dotenv
from telethon import TelegramClient, events, functions, utils
from telethon.errors import FloodWaitError
from telethon.sessions import StringSession
from telethon.tl.types import MessageEntityBold, MessageMediaWebPage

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
        # Use a separate session authenticated as a real Telegram user, not as a bot.
        "session_name": os.getenv("SESSION_NAME", "hustlex_user_session").strip() or "hustlex_user_session",
        "session_string": os.getenv("SESSION_STRING", "").strip(),
        "source_channels": source_channels,
        "target_channel": target_channel,
        "keywords": keywords,
        "custom_header": os.getenv("CUSTOM_HEADER", "").strip().replace("\\n", "\n"),
        "custom_footer": os.getenv("CUSTOM_FOOTER", "").strip().replace("\\n", "\n"),
        "include_source": os.getenv("INCLUDE_SOURCE_ATTRIBUTION", "true").strip().lower()
        in ("1", "true", "yes", "on"),
        "dedup_db": os.getenv("DEDUP_DB", "seen_jobs.db").strip() or "seen_jobs.db",
        "supabase_url": os.getenv("SUPABASE_URL", "").strip().rstrip("/"),
        "supabase_key": os.getenv("SUPABASE_KEY", "").strip(),
        "dedup_days": int(os.getenv("DEDUP_DAYS", "30").strip() or "30"),
        "dedup_similarity": float(os.getenv("DEDUP_SIMILARITY", "0.85").strip() or "0.85"),
        "filter_jobs_only": os.getenv("FILTER_JOBS_ONLY", "true").strip().lower()
        in ("1", "true", "yes", "on"),
        "min_job_text_length": int(os.getenv("MIN_JOB_TEXT_LENGTH", "40").strip() or "40"),
        "bot_token": os.getenv("BOT_TOKEN", "").strip(),
        "linkedin_imap_host": os.getenv("LINKEDIN_IMAP_HOST", "imap.gmail.com").strip() or "imap.gmail.com",
        "linkedin_email_user": os.getenv("LINKEDIN_EMAIL_USER", "").strip(),
        "linkedin_email_password": os.getenv("LINKEDIN_EMAIL_PASSWORD", "").strip(),
        "linkedin_poll_interval": int(os.getenv("LINKEDIN_POLL_INTERVAL", "300").strip() or "300"),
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
    "hackathon",
    "datathon",
    "ideathon",
    "buildathon",
    "fellowship",
    "scholarship",
    "bootcamp",
    "coding challenge",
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


class SupabaseJobDeduplicator:
    """Persistent Supabase PostgREST-backed deduplicator for cloud deployments."""

    def __init__(
        self,
        supabase_url: str,
        supabase_key: str,
        max_age_days: int = 30,
        similarity_threshold: float = 0.85,
    ):
        self.rest_base = f"{supabase_url.rstrip('/')}/rest/v1"
        self.supabase_key = supabase_key
        self.max_age_days = max_age_days
        self.similarity_threshold = similarity_threshold
        self.prune()

    def _request(
        self,
        method: str,
        path: str,
        payload=None,
        extra_headers: Optional[dict] = None,
    ):
        url = f"{self.rest_base}{path}"
        headers = {
            "apikey": self.supabase_key,
            "Authorization": f"Bearer {self.supabase_key}",
            "Content-Type": "application/json",
        }
        if extra_headers:
            headers.update(extra_headers)
        data = json.dumps(payload).encode("utf-8") if payload is not None else None
        req = urllib.request.Request(url, data=data, headers=headers, method=method)
        with urllib.request.urlopen(req, timeout=15) as resp:
            body = resp.read().decode("utf-8").strip()
            return json.loads(body) if body else None

    def prune(self) -> None:
        cutoff = time.time() - (self.max_age_days * 86400)
        try:
            self._request("DELETE", f"/seen_jobs?created_at=lt.{cutoff}")
            self._request("DELETE", f"/seen_media?created_at=lt.{cutoff}")
        except Exception as exc:
            logger.warning("Failed to prune old Supabase dedup rows: %s", exc)

    def is_duplicate(self, raw_text: str, media_keys: List[str]) -> Tuple[bool, str]:
        """Return (True, reason) if this post matches a previously reposted job."""
        norm = normalize_for_dedup(raw_text)
        if norm:
            text_hash = hashlib.sha256(norm.encode("utf-8")).hexdigest()
            rows = self._request(
                "GET",
                f"/seen_jobs?select=text_hash&text_hash=eq.{text_hash}&limit=1",
            )
            if rows:
                return True, "exact text match"

            if len(norm) >= 40:
                recent = (
                    self._request(
                        "GET",
                        "/seen_jobs?select=norm_text&order=created_at.desc&limit=300",
                    )
                    or []
                )
                for row in recent:
                    prev_text = row.get("norm_text", "")
                    if len(prev_text) < 40:
                        continue
                    ratio = difflib.SequenceMatcher(None, norm, prev_text).ratio()
                    if ratio >= self.similarity_threshold:
                        return True, f"similar text ({ratio:.0%})"
        elif media_keys:
            quoted = ",".join(urllib.parse.quote(k, safe="") for k in media_keys)
            rows = self._request(
                "GET",
                f"/seen_media?select=media_key&media_key=in.({quoted})&limit=1",
            )
            if rows:
                return True, "duplicate media"

        return False, ""

    def mark_seen(self, raw_text: str, media_keys: List[str]) -> None:
        """Record a reposted job in Supabase so future duplicates are skipped."""
        now = time.time()
        norm = normalize_for_dedup(raw_text)
        if norm:
            text_hash = hashlib.sha256(norm.encode("utf-8")).hexdigest()
            self._request(
                "POST",
                "/seen_jobs?on_conflict=text_hash",
                payload={"text_hash": text_hash, "norm_text": norm, "created_at": now},
                extra_headers={"Prefer": "resolution=ignore-duplicates"},
            )
        if media_keys:
            self._request(
                "POST",
                "/seen_media?on_conflict=media_key",
                payload=[
                    {"media_key": key, "created_at": now} for key in media_keys
                ],
                extra_headers={"Prefer": "resolution=ignore-duplicates"},
            )

    def close(self) -> None:
        pass


def matches_keywords(text: str, keywords: List[str]) -> bool:
    """Return True if no keywords are configured or if any keyword matches as a distinct term."""
    if not keywords:
        return True
    lowered = (text or "").lower()
    for kw in keywords:
        pattern = rf"(?<![a-z0-9]){re.escape(kw)}(?![a-z0-9])"
        if re.search(pattern, lowered):
            return True
    return False


def _shift_entities_utf16(entities, offset_delta: int):
    """Shift all entity offsets by a positive UTF-16 delta."""
    if not entities or offset_delta <= 0:
        return list(entities) if entities else []
    shifted = []
    for ent in entities:
        cloned = _clone_entity_with_range(
            ent,
            getattr(ent, "offset", 0) + offset_delta,
            getattr(ent, "length", 0),
        )
        if cloned is not None:
            shifted.append(cloned)
    return shifted


def build_text_and_entities(
    message_text: str,
    entities,
    custom_footer: str,
    max_length: int = 4096,
    source_channels: Optional[List[Union[int, str]]] = None,
    custom_header: str = "",
    source_label: Optional[str] = None,
):
    """Strip non-apply/non-form links, then add optional header, source attribution, and footer."""
    cleaned_body, cleaned_entities = strip_non_apply_links(
        message_text or "", entities, source_channels=source_channels
    )
    # Strip personal email greeting lines like "Hi Yohannes," if present
    cleaned_body = re.sub(
        r"(?im)^(?:hi|hello)\s+[a-z]{2,30}[,!]?\s*(?:\r?\n)+",
        "",
        cleaned_body,
    )
    body = cleaned_body.strip()

    header = (custom_header or "").strip()
    footer_parts: List[str] = []
    cleaned_source = (source_label or "").strip()
    if cleaned_source and cleaned_source.lower() != "unknown":
        footer_parts.append(f"📌 From: {cleaned_source}")
    if (custom_footer or "").strip():
        footer_parts.append(custom_footer.strip())
    footer_block = "\n\n".join(footer_parts)

    prefix = f"{header}\n\n" if (header and (body or footer_block)) else header
    suffix = f"\n\n{footer_block}" if (footer_block and body) else footer_block

    if len(prefix) + len(body) + len(suffix) > max_length:
        allowed_body = max(0, max_length - len(prefix) - len(suffix) - 3)
        if allowed_body > 0 and body:
            body = body[:allowed_body].rstrip() + "..."
            cleaned_entities = _clip_entities_utf16(cleaned_entities, body)
        else:
            body = ""
            cleaned_entities = None
        prefix = f"{header}\n\n" if (header and (body or footer_block)) else header
        suffix = f"\n\n{footer_block}" if (footer_block and body) else footer_block

    text = f"{prefix}{body}{suffix}"
    if len(text) > max_length:
        text = text[:max_length]

    final_entities: List = []
    if header:
        header_u16 = _utf16_len(header)
        if header_u16 <= _utf16_len(text):
            final_entities.append(MessageEntityBold(offset=0, length=header_u16))

    if body and cleaned_entities:
        body_offset_u16 = _utf16_len(prefix)
        final_entities.extend(_shift_entities_utf16(cleaned_entities, body_offset_u16))

    final_entities = _clip_entities_utf16(final_entities, text)
    return text, (final_entities or None)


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


_FORM_URL_PATTERNS = (
    "docs.google.com/forms",
    "forms.gle/",
    "forms.office.com/",
    "forms.microsoft.com/",
    "typeform.com/",
    "jotform.com/",
    "tally.so/",
    "airtable.com/app",
    "airtable.com/shr",
    "airtable.com/pag",
    "surveymonkey.com/",
    "kobotoolbox.org/",
    "form.jotform",
    "forms.app/",
    "wufoo.com/",
)

_JOB_PORTAL_URL_PATTERNS = (
    "greenhouse.io/",
    "lever.co/",
    "workable.com/",
    "smartrecruiters.com/",
    "myworkdayjobs.com/",
    "breezy.hr/",
    "ashbyhq.com/",
    "bamboohr.com/",
    "linkedin.com/jobs/",
    "indeed.com/",
    "glassdoor.com/job",
    "ethiojobs.net/",
    "geezjobs.com/",
    "effoysira.com/",
    "dereja.com/",
    "afriworket.com/",
    "haile.com/",
)

_SOCIAL_OR_CHANNEL_DOMAINS = (
    "t.me/",
    "telegram.me/",
    "telegram.dog/",
    "youtube.com/",
    "youtu.be/",
    "tiktok.com/",
    "instagram.com/",
    "facebook.com/",
    "fb.me/",
    "fb.com/",
    "x.com/",
    "twitter.com/",
    "whatsapp.com/channel",
    "chat.whatsapp.com/",
    "discord.gg/",
    "discord.com/invite",
    "linktr.ee/",
    "linkedin.com/company",
    "linkedin.com/in/",
)

_APPLY_CONTEXT_WORDS = (
    "apply",
    "application",
    "form",
    "register",
    "registration",
    "submit",
    "cv",
    "resume",
    "vacancy",
    "career",
    "portal",
    "hire",
    "job link",
)

_PROMO_CONTEXT_WORDS = (
    "join",
    "subscribe",
    "follow",
    "share",
    "advertise",
    "promo",
    "channel",
    "group",
    "community",
    "telegram",
    "youtube",
    "tiktok",
    "instagram",
    "facebook",
    "twitter",
    "for more",
    "more jobs",
    "more vacanc",
    "stay tuned",
    "contact admin",
    "dm for",
)

_URL_IN_TEXT_RE = re.compile(
    r"(?:https?://|www\.)[^\s<>()]+|(?:t\.me|telegram\.me|forms\.gle|youtu\.be)/[^\s<>()]+",
    re.IGNORECASE,
)
_BARE_DOMAIN_RE = re.compile(
    r"(?<![@\w/.-])(?:[A-Za-z0-9-]+\.)+(?:com|net|org|et|io|co|me|info|app|xyz|tv)(?:/[^\s<>()|]*)?(?![\w.-])",
    re.IGNORECASE,
)
_STANDALONE_MENTION_RE = re.compile(r"(?<![\w.])@[A-Za-z0-9_]{4,}")
_PROMO_ONLY_LINE_RE = re.compile(
    r"^[\s\W_]*(?:join|follow|subscribe|share|visit|find\s+us|connect|for\s+more|"
    r"more\s+jobs|more\s+vacanc|our\s+channel|telegram|channel|admin|dm\s+for|"
    r"advertisement|promo|contact\s+us\s+on\s+telegram|link|source|via|credit|"
    r"from|posted\s+by|reposted\s+from|watch|website|prohub)"
    r"[\s\w,:;|/•·\-–—!.\U00010000-\U0010ffff]*$",
    re.IGNORECASE,
)
_STANDALONE_PROMO_LINE_RE = re.compile(
    r"^[\s\W_]*(?:share\s+(?:to|with)\s+(?:your\s+)?friends?|join\s+(?:our\s+)?(?:channel|group|us)|"
    r"follow\s+us|subscribe(?:\s+to\s+our\s+channel)?|for\s+more\s+jobs?|"
    r"more\s+jobs?\s*:?|more\s+vacanc(?:y|ies)\s*:?|contact\s+admin|dm\s+for\s+promo)"
    r"[\s\W_\U00010000-\U0010ffff]*$",
    re.IGNORECASE,
)
_ATTRIBUTION_LINE_RE = re.compile(
    r"^[\s\W_]*(?:from|source|via|credit|posted\s+by|reposted\s+from)\s*:",
    re.IGNORECASE,
)
_HASHTAG_ONLY_LINE_RE = re.compile(
    r"^(?:\s*#[A-Za-z0-9_]+[\s,|•·\-–—]*)+\s*$"
)


def _utf16_len(s: str) -> int:
    return len(s.encode("utf-16-le")) // 2


def _utf16_index_map(text: str) -> List[int]:
    """Map each Python char index (0..len(text)) to its UTF-16 code-unit offset."""
    mapping = [0] * (len(text) + 1)
    pos = 0
    for i, ch in enumerate(text):
        mapping[i] = pos
        pos += 2 if ord(ch) > 0xFFFF else 1
    mapping[len(text)] = pos
    return mapping


def _clip_entities_utf16(entities, text: str):
    if not entities:
        return entities
    limit = _utf16_len(text)
    return [
        ent
        for ent in entities
        if getattr(ent, "offset", 0) + getattr(ent, "length", 0) <= limit
    ]


def _clone_entity_with_range(ent, new_offset: int, new_length: int):
    cls = type(ent)
    kwargs = {"offset": new_offset, "length": new_length}
    if hasattr(ent, "url") and getattr(ent, "url", None) is not None:
        kwargs["url"] = ent.url
    if hasattr(ent, "language") and getattr(ent, "language", None) is not None:
        kwargs["language"] = ent.language
    try:
        return cls(**kwargs)
    except Exception:
        return None


_TG_URL_RE = re.compile(
    r"^(?:https?://)?(?:t\.me|telegram\.me|telegram\.dog)/([^/?#]+)(?:/([^?#]*))?",
    re.IGNORECASE,
)
_TG_NON_USER_HANDLES = frozenset({"joinchat", "c", "s", "addstickers", "addemoji", "share", "iv", "proxy"})
_NON_APPLY_ANCHOR_WORDS = (
    "bookmark",
    "comment",
    "join",
    "subscribe",
    "follow",
    "share",
    "advertise",
    "promo",
    "channel",
    "community",
    "group",
)


def is_apply_or_form_link(
    url: str,
    anchor_text: str = "",
    context_text: str = "",
    source_handles: Optional[set] = None,
) -> bool:
    """Return True if a URL is a job application link or form rather than a channel/promo link."""
    url_norm = (url or "").strip().lower()
    if not url_norm:
        return False

    if url_norm.startswith("mailto:"):
        return True

    tg_match = _TG_URL_RE.match(url_norm)
    tg_handle = tg_match.group(1).lower() if tg_match else ""
    tg_subpath = (tg_match.group(2) or "").strip("/") if tg_match else ""

    if source_handles and tg_handle and tg_handle in source_handles:
        return False

    # Always keep known form builders and ATS/job portals
    if any(pat in url_norm for pat in _FORM_URL_PATTERNS):
        return True
    if any(pat in url_norm for pat in _JOB_PORTAL_URL_PATTERNS):
        return True

    anchor_low = (anchor_text or "").lower()
    context_low = (context_text or "").lower()

    # Reject channel / social / invite links unless explicitly marked as an apply/form/detail bot or HR contact
    is_social = any(dom in url_norm for dom in _SOCIAL_OR_CHANNEL_DOMAINS)
    if is_social:
        if not tg_match:
            return False
        if any(w in anchor_low for w in _NON_APPLY_ANCHOR_WORDS):
            return False
        if tg_handle.startswith("+") or tg_handle in _TG_NON_USER_HANDLES:
            return False

        is_tg_bot_or_app = (
            "bot" in tg_handle
            or "start=" in url_norm
            or "startapp=" in url_norm
            or tg_subpath in ("apply", "app", "applicantapp")
        )
        if is_tg_bot_or_app:
            return any(
                w in anchor_low
                for w in ("apply", "form", "application", "register", "detail", "ዝርዝር", "አመልክት", "view", "open")
            )

        # Direct Telegram HR/recruiter username link (e.g. t.me/RecruiterHandle) with explicit Apply label
        is_direct_user_link = not tg_subpath and "thread=" not in url_norm
        if is_direct_user_link:
            return any(w in anchor_low for w in ("apply", "application", "register", "አመልክት"))

        return False

    # Explicit promo wording on anchor -> drop
    if any(w in anchor_low for w in ("join", "subscribe", "follow", "share", "advertise", "promo")):
        return False

    # Keep URLs whose path/subdomain clearly looks like an apply/form/career page
    if any(
        tok in url_norm
        for tok in (
            "/apply",
            "/application",
            "/form",
            "/register",
            "/registration",
            "/career",
            "/careers",
            "/job/",
            "/jobs/",
            "/vacanc",
            "apply.",
            "careers.",
            "jobs.",
            "form.",
            "forms.",
        )
    ):
        return True

    # Keep if anchor text or immediate surrounding line signals applying / form submission
    if any(w in anchor_low for w in _APPLY_CONTEXT_WORDS):
        return True
    if any(w in context_low for w in _APPLY_CONTEXT_WORDS) and not any(
        p in context_low for p in _PROMO_CONTEXT_WORDS
    ):
        return True

    return False


def strip_non_apply_links(
    message_text: str,
    entities,
    source_channels: Optional[List[Union[int, str]]] = None,
):
    """Remove non-apply/non-form links and @channel mentions while keeping apply links, forms, emails, and formatting."""
    text = message_text or ""
    if not text:
        return "", entities

    source_handles = {
        str(ch).lstrip("@").lower()
        for ch in (source_channels or [])
        if isinstance(ch, str) and ch.strip()
    }

    u16_map = _utf16_index_map(text)
    # Build inverse map UTF-16 offset -> char index
    u16_to_char = {u16_off: idx for idx, u16_off in enumerate(u16_map)}

    # Track character ranges to remove: list of (start_char, end_char)
    remove_ranges: List[Tuple[int, int]] = []
    # Track entity indices to drop (e.g., stripped text_link / url / mention)
    dropped_entity_indices = set()
    kept_link_char_ranges: List[Tuple[int, int]] = []

    def line_context(start_idx: int, end_idx: int) -> str:
        line_start = text.rfind("\n", 0, start_idx) + 1
        line_end = text.find("\n", end_idx)
        if line_end == -1:
            line_end = len(text)
        return text[line_start:line_end]

    # 1. Inspect Telegram entities first (text_link, url, mention)
    ent_list = list(entities) if entities else []
    for i, ent in enumerate(ent_list):
        ent_name = type(ent).__name__
        off = getattr(ent, "offset", 0)
        length = getattr(ent, "length", 0)
        s_char = u16_to_char.get(off)
        e_char = u16_to_char.get(off + length)
        if s_char is None or e_char is None:
            continue
        ent_text = text[s_char:e_char]
        ctx = line_context(s_char, e_char)

        if ent_name == "MessageEntityTextUrl":
            url = getattr(ent, "url", "") or ""
            if is_apply_or_form_link(url, anchor_text=ent_text, context_text=ctx, source_handles=source_handles):
                kept_link_char_ranges.append((s_char, e_char))
            else:
                dropped_entity_indices.add(i)
                # Remove promo anchor text if it's purely a link label/channel promo
                if any(
                    w in ent_text.lower()
                    for w in ("join", "subscribe", "follow", "channel", "click here", "here", "t.me", "telegram", "@")
                ):
                    remove_ranges.append((s_char, e_char))
        elif ent_name == "MessageEntityUrl":
            if is_apply_or_form_link(ent_text, anchor_text="", context_text=ctx, source_handles=source_handles):
                kept_link_char_ranges.append((s_char, e_char))
            else:
                dropped_entity_indices.add(i)
                remove_ranges.append((s_char, e_char))
        elif ent_name == "MessageEntityMention":
            dropped_entity_indices.add(i)
            remove_ranges.append((s_char, e_char))

    def overlaps_kept(s: int, e: int) -> bool:
        return any(s < ke and e > ks for ks, ke in kept_link_char_ranges)

    # 2. Catch any plain-text URLs that did not have entities
    for match in _URL_IN_TEXT_RE.finditer(text):
        s, e = match.span()
        # Trim trailing sentence punctuation
        raw_url = match.group(0)
        trimmed = raw_url.rstrip(".,;:!?)")
        e = s + len(trimmed)
        if e <= s or overlaps_kept(s, e):
            continue
        ctx = line_context(s, e)
        if is_apply_or_form_link(trimmed, anchor_text="", context_text=ctx, source_handles=source_handles):
            kept_link_char_ranges.append((s, e))
        else:
            remove_ranges.append((s, e))

    # 3. Catch bare domains on non-apply lines (e.g. afriworket.com, prohubethiopia.com)
    for match in _BARE_DOMAIN_RE.finditer(text):
        s, e = match.span()
        if overlaps_kept(s, e):
            continue
        domain_str = match.group(0)
        ctx = line_context(s, e)
        # Never keep domains inside attribution lines ("From: afriworket.com | @...")
        if _ATTRIBUTION_LINE_RE.match(ctx):
            remove_ranges.append((s, e))
            continue
        if is_apply_or_form_link(f"https://{domain_str}", anchor_text="", context_text=ctx, source_handles=source_handles):
            kept_link_char_ranges.append((s, e))
        else:
            remove_ranges.append((s, e))

    # 4. Catch any plain-text @channel mentions (emails like hr@company.com are ignored)
    for match in _STANDALONE_MENTION_RE.finditer(text):
        s, e = match.span()
        if overlaps_kept(s, e):
            continue
        remove_ranges.append((s, e))

    # 5. Remove whole attribution lines ("From: ...", "Source: ..."), standalone promo lines,
    #    and hashtag-only footer lines ("#Freelance #ProHubEthiopia #EthiopiaJobs")
    line_pos = 0
    for line in text.splitlines(keepends=True):
        line_len = len(line)
        stripped = line.rstrip("\r\n")
        low_stripped = stripped.lower()
        has_apply_hint = any(
            w in low_stripped for w in ("apply", "form", "mailto:", "forms.gle", "docs.google.com/forms")
        )
        if _ATTRIBUTION_LINE_RE.match(stripped) and ("@" in stripped or "." in stripped or "|" in stripped):
            remove_ranges.append((line_pos, line_pos + line_len))
        elif _STANDALONE_PROMO_LINE_RE.match(stripped):
            remove_ranges.append((line_pos, line_pos + line_len))
        elif not has_apply_hint and _HASHTAG_ONLY_LINE_RE.match(stripped):
            remove_ranges.append((line_pos, line_pos + line_len))
        line_pos += line_len

    # Merge overlapping removal ranges
    if remove_ranges:
        remove_ranges.sort()
        merged: List[Tuple[int, int]] = [remove_ranges[0]]
        for s, e in remove_ranges[1:]:
            prev_s, prev_e = merged[-1]
            if s <= prev_e:
                merged[-1] = (prev_s, max(prev_e, e))
            else:
                merged.append((s, e))
    else:
        merged = []

    # Build character keep mask
    keep = [True] * len(text)
    removed_line_flags = set()
    for s, e in merged:
        # Track which lines had removals
        line_start = text.rfind("\n", 0, s) + 1
        for idx in range(s, e):
            keep[idx] = False
        removed_line_flags.add(line_start)

    # Drop lines that became empty, promo-only, or channel-signature pipe lines
    # (e.g. "📢 ProHub Ethiopia 🇪🇹 | @ProHubEthiopia" -> "📢 ProHub Ethiopia 🇪🇹 |")
    pos = 0
    for line in text.splitlines(keepends=True):
        line_len = len(line)
        content_len = len(line.rstrip("\r\n"))
        if pos in removed_line_flags:
            orig_content = text[pos : pos + content_len]
            remaining = "".join(text[pos + j] for j in range(content_len) if keep[pos + j]).strip()
            has_kept_link = any(pos <= ks < pos + content_len for ks, _ in kept_link_char_ranges)
            is_channel_sig = (not has_kept_link) and (
                remaining.endswith("|")
                or remaining.startswith("|")
                or ("|" in orig_content and "@" in orig_content)
            )
            if not remaining or _PROMO_ONLY_LINE_RE.match(remaining) or is_channel_sig:
                for j in range(line_len):
                    keep[pos + j] = False
        pos += line_len

    # Reconstruct text & build old-char -> new-char prefix map
    old_to_new_u16 = [0] * (len(text) + 1)
    out_chars: List[str] = []
    new_u16 = 0
    consecutive_newlines = 0
    for idx, ch in enumerate(text):
        old_to_new_u16[idx] = new_u16
        if not keep[idx]:
            continue
        if ch == "\n":
            consecutive_newlines += 1
            if consecutive_newlines > 2:
                continue
        else:
            if ch not in (" ", "\t", "\r"):
                consecutive_newlines = 0
        out_chars.append(ch)
        new_u16 += 2 if ord(ch) > 0xFFFF else 1
    old_to_new_u16[len(text)] = new_u16

    cleaned_text = "".join(out_chars).strip()
    # Account for any leading whitespace stripped
    raw_joined = "".join(out_chars)
    leading_stripped = len(raw_joined) - len(raw_joined.lstrip())
    lead_u16 = _utf16_len(raw_joined[:leading_stripped]) if leading_stripped else 0
    max_u16 = _utf16_len(cleaned_text)

    if not ent_list:
        return cleaned_text, entities

    new_entities = []
    for i, ent in enumerate(ent_list):
        if i in dropped_entity_indices:
            continue
        off = getattr(ent, "offset", 0)
        length = getattr(ent, "length", 0)
        s_char = u16_to_char.get(off)
        e_char = u16_to_char.get(off + length)
        if s_char is None or e_char is None:
            continue
        new_s = max(0, old_to_new_u16[s_char] - lead_u16)
        new_e = min(max_u16, old_to_new_u16[e_char] - lead_u16)
        if new_e <= new_s:
            continue
        cloned = _clone_entity_with_range(ent, new_s, new_e - new_s)
        if cloned is not None:
            new_entities.append(cloned)

    return cleaned_text, (new_entities or None)


def extract_apply_buttons(messages, source_channels: List[Union[int, str]]):
    """Extract inline URL buttons strictly for apply links and forms, skipping channel/promo buttons."""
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
                if not is_apply_or_form_link(
                    url,
                    anchor_text=btn_text,
                    context_text=btn_text,
                    source_handles=source_handles,
                ):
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


_LINKEDIN_JOB_ID_RE = re.compile(
    r"https?://(?:[a-z0-9-]+\.)?linkedin\.com/(?:comm/)?jobs/view/(\d+)",
    re.IGNORECASE,
)


class _LinkedInJobHTMLParser(HTMLParser):
    """Extract LinkedIn job URLs and their visible anchor/surrounding text from alert emails."""

    def __init__(self):
        super().__init__()
        self._in_a = False
        self._cur_href = ""
        self._cur_text: List[str] = []
        self._skip_depth = 0
        self.anchors: List[Tuple[str, str]] = []
        self.text_chunks: List[str] = []

    def handle_starttag(self, tag, attrs):
        t = tag.lower()
        if t in ("script", "style", "head"):
            self._skip_depth += 1
            return
        if self._skip_depth:
            return
        if t == "a":
            href = dict(attrs).get("href", "")
            self._in_a = True
            self._cur_href = href
            self._cur_text = []
        elif t in ("br", "p", "div", "tr", "li", "h1", "h2", "h3", "h4"):
            self.text_chunks.append("\n")

    def handle_endtag(self, tag):
        t = tag.lower()
        if t in ("script", "style", "head"):
            self._skip_depth = max(0, self._skip_depth - 1)
            return
        if self._skip_depth:
            return
        if t == "a" and self._in_a:
            anchor_text = _WHITESPACE_RE.sub(" ", "".join(self._cur_text)).strip()
            if self._cur_href:
                self.anchors.append((self._cur_href, anchor_text))
            self._in_a = False
            self._cur_href = ""
            self._cur_text = []
        elif t in ("p", "div", "tr", "li", "h1", "h2", "h3", "h4"):
            self.text_chunks.append("\n")

    def handle_data(self, data):
        if self._skip_depth:
            return
        if self._in_a:
            self._cur_text.append(data)
        self.text_chunks.append(data)


def parse_linkedin_alert_email(raw_bytes: bytes) -> List[dict]:
    """Parse a raw LinkedIn Job Alert email into a list of {job_id, url, title, details} dicts."""
    msg = email.message_from_bytes(raw_bytes)
    html_parts: List[str] = []
    text_parts: List[str] = []

    if msg.is_multipart():
        for part in msg.walk():
            if part.get_content_maintype() == "multipart":
                continue
            ctype = part.get_content_type()
            payload = part.get_payload(decode=True)
            if not payload:
                continue
            charset = part.get_content_charset() or "utf-8"
            decoded = payload.decode(charset, errors="replace")
            if ctype == "text/html":
                html_parts.append(decoded)
            elif ctype == "text/plain":
                text_parts.append(decoded)
    else:
        payload = msg.get_payload(decode=True)
        if payload:
            charset = msg.get_content_charset() or "utf-8"
            decoded = payload.decode(charset, errors="replace")
            if msg.get_content_type() == "text/html":
                html_parts.append(decoded)
            else:
                text_parts.append(decoded)

    jobs_by_id: dict[str, dict] = {}
    if html_parts:
        parser = _LinkedInJobHTMLParser()
        parser.feed("\n".join(html_parts))
        full_text = html.unescape("".join(parser.text_chunks))
        lines = [_WHITESPACE_RE.sub(" ", ln).strip() for ln in full_text.splitlines()]
        lines = [ln for ln in lines if ln]

        for href, anchor_text in parser.anchors:
            m = _LINKEDIN_JOB_ID_RE.search(href)
            if not m:
                continue
            job_id = m.group(1)
            clean_url = f"https://www.linkedin.com/jobs/view/{job_id}/"
            title = html.unescape(anchor_text).strip()
            low_title = title.lower()
            if (
                not title
                or low_title in ("view job", "apply", "apply now", "see all jobs")
                or low_title.startswith(("hi ", "hello ", "new jobs", "your job alert"))
            ):
                continue

            details = ""
            for idx, ln in enumerate(lines):
                if title in ln:
                    extra = [
                        cand
                        for cand in lines[idx + 1 : idx + 3]
                        if cand
                        and not cand.lower().startswith(
                            ("view job", "apply", "see all", "unsubscribe", "hi ", "hello ", "new jobs", "your job alert")
                        )
                        and len(cand) <= 120
                    ]
                    if extra:
                        details = " • ".join(extra)
                    break

            if job_id not in jobs_by_id:
                jobs_by_id[job_id] = {
                    "job_id": job_id,
                    "url": clean_url,
                    "title": title,
                    "details": details,
                }

    if not jobs_by_id and text_parts:
        plain = "\n".join(text_parts)
        plain_lines = [ln.strip() for ln in plain.splitlines() if ln.strip()]
        for idx, ln in enumerate(plain_lines):
            m = _LINKEDIN_JOB_ID_RE.search(ln)
            if not m:
                continue
            job_id = m.group(1)
            if job_id in jobs_by_id:
                continue
            clean_url = f"https://www.linkedin.com/jobs/view/{job_id}/"
            title = plain_lines[idx - 1] if idx > 0 else f"LinkedIn Job {job_id}"
            jobs_by_id[job_id] = {
                "job_id": job_id,
                "url": clean_url,
                "title": title,
                "details": "",
            }

    return list(jobs_by_id.values())


def fetch_linkedin_alert_jobs(host: str, user: str, password: str) -> List[dict]:
    """Fetch unread LinkedIn Job Alert emails via IMAP and extract job listings."""
    if not user or not password:
        return []

    extracted: List[dict] = []
    mail = imaplib.IMAP4_SSL(host, timeout=20)
    try:
        mail.login(user, password)
        status, _ = mail.select("INBOX")
        if status != "OK":
            return []
        status, data = mail.search(None, "UNSEEN", "FROM", "jobalerts-noreply@linkedin.com")
        if status != "OK" or not data or not data[0]:
            return []

        # Process up to the 5 most recent unread alerts per poll to avoid flooding the channel
        for msg_num in data[0].split()[-5:]:
            status, msg_data = mail.fetch(msg_num, "(RFC822)")
            if status != "OK" or not msg_data:
                continue
            raw_bytes = next(
                (item[1] for item in msg_data if isinstance(item, tuple) and len(item) > 1),
                None,
            )
            if not raw_bytes:
                continue
            extracted.extend(parse_linkedin_alert_email(raw_bytes))
            mail.store(msg_num, "+FLAGS", "\\Seen")
    finally:
        try:
            mail.close()
        except Exception:
            pass
        try:
            mail.logout()
        except Exception:
            pass

    return extracted


async def main() -> None:
    cfg = load_config()
    if cfg["supabase_url"] and cfg["supabase_key"]:
        dedup = SupabaseJobDeduplicator(
            supabase_url=cfg["supabase_url"],
            supabase_key=cfg["supabase_key"],
            max_age_days=cfg["dedup_days"],
            similarity_threshold=cfg["dedup_similarity"],
        )
        logger.info("Using Supabase deduplication store (%s).", cfg["supabase_url"])
    else:
        dedup = JobDeduplicator(
            db_path=cfg["dedup_db"],
            max_age_days=cfg["dedup_days"],
            similarity_threshold=cfg["dedup_similarity"],
        )
        logger.info("Using local SQLite deduplication store (%s).", cfg["dedup_db"])
    dedup_lock = asyncio.Lock()
    last_seen_msg_id: dict[int, int] = {}
    processed_msg_keys: set[tuple[int, int]] = set()
    session = StringSession(cfg["session_string"]) if cfg["session_string"] else cfg["session_name"]
    client = TelegramClient(
        session,
        cfg["api_id"],
        cfg["api_hash"],
        connection_retries=-1,
        retry_delay=5,
        auto_reconnect=True,
    )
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
            source_channels=cfg["source_channels"],
            custom_header=cfg["custom_header"],
            source_label=source_label if cfg["include_source"] else None,
        )
        if not has_sendable_media and (not text or not (msg.message or "").strip()):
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

        source_label = format_source_label(event)
        caption_msg = next((m for m in messages if m.message), messages[0])
        text, entities = build_text_and_entities(
            caption_msg.message,
            caption_msg.entities,
            cfg["custom_footer"],
            max_length=1024,
            source_channels=cfg["source_channels"],
            custom_header=cfg["custom_header"],
            source_label=source_label if cfg["include_source"] else None,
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
    if getattr(me, "bot", False):
        logger.error(
            "This Telethon session is authenticated as a BOT. Source-channel history "
            "and polling require a USER account. Set SESSION_NAME=hustlex_user_session "
            "in .env (or another new session name), restart, and sign in with your "
            "personal Telegram phone number. Keep BOT_TOKEN for posting to the target channel."
        )
        await client.disconnect()
        dedup.close()
        return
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
    run_once = ("--once" in sys.argv) or os.getenv("RUN_ONCE", "").strip().lower() in (
        "1",
        "true",
        "yes",
        "on",
    )
    once_limit = int(os.getenv("ONCE_FETCH_LIMIT", "10").strip() or "10")

    async def process_linkedin_alerts() -> None:
        if not cfg["linkedin_email_user"] or not cfg["linkedin_email_password"]:
            return
        try:
            jobs = await asyncio.to_thread(
                fetch_linkedin_alert_jobs,
                cfg["linkedin_imap_host"],
                cfg["linkedin_email_user"],
                cfg["linkedin_email_password"],
            )
        except Exception as exc:
            logger.warning("LinkedIn email alert check failed: %s", exc)
            return

        for job in jobs:
            raw_body = job["title"]
            if job.get("details"):
                raw_body += f"\n{job['details']}"
            raw_body += f"\n\nApply on LinkedIn: {job['url']}"

            if not matches_keywords(raw_body, cfg["keywords"]):
                logger.info("Skipped LinkedIn job '%s' (did not match JOB_KEYWORDS).", job["title"])
                continue

            text, entities = build_text_and_entities(
                raw_body,
                None,
                cfg["custom_footer"],
                max_length=4096,
                source_channels=cfg["source_channels"],
                custom_header=cfg["custom_header"],
                source_label="LinkedIn" if cfg["include_source"] else None,
            )
            buttons = (
                [[{"text": "Apply on LinkedIn", "url": job["url"]}]]
                if bot_poster is not None
                else None
            )

            async def _send(post_text=text, post_entities=entities, post_buttons=buttons):
                if bot_poster is not None:
                    await bot_poster.send_message(
                        cfg["target_channel"],
                        text=post_text,
                        entities=post_entities,
                        link_preview=False,
                        buttons=post_buttons,
                    )
                else:
                    await send_with_retry(
                        lambda: client.send_message(
                            cfg["target_channel"],
                            message=post_text,
                            formatting_entities=post_entities,
                            link_preview=False,
                        )
                    )

            try:
                await repost_if_unique(
                    raw_body,
                    [],
                    f"LinkedIn job {job['job_id']}",
                    _send,
                )
            except Exception as exc:
                logger.exception("Failed to repost LinkedIn job %s: %s", job["job_id"], exc)

    if run_once:
        logger.info("Running in one-shot mode (checking last %d messages per channel)...", once_limit)
        try:
            for ch in cfg["source_channels"]:
                try:
                    entity = await client.get_entity(ch)
                    chat_id = utils.get_peer_id(entity)
                    label = f"@{entity.username}" if getattr(entity, "username", None) else str(ch)
                    recent = await client.get_messages(entity, limit=once_limit)
                    for m in reversed(recent):
                        await process_single_message(m, chat_id, label)
                    await asyncio.sleep(0.5)
                except Exception as exc:
                    logger.warning("Failed one-shot fetch for %s: %s", ch, exc)
            await process_linkedin_alerts()
        finally:
            await client.disconnect()
            dedup.close()
        logger.info("One-shot run complete.")
        return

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

    async def linkedin_poll_loop() -> None:
        if not cfg["linkedin_email_user"] or not cfg["linkedin_email_password"]:
            return
        logger.info(
            "LinkedIn Job Alert email polling enabled (every %ds).",
            cfg["linkedin_poll_interval"],
        )
        while True:
            try:
                await process_linkedin_alerts()
            except asyncio.CancelledError:
                raise
            except Exception as exc:
                logger.debug("LinkedIn poll loop error: %s", exc)
            await asyncio.sleep(max(60, cfg["linkedin_poll_interval"]))

    logger.info("Listening for new job posts (real-time + fast poll)... Press Ctrl+C to stop.")

    keepalive_task = asyncio.create_task(keepalive_loop())
    poll_task = asyncio.create_task(poll_channels_loop())
    linkedin_task = asyncio.create_task(linkedin_poll_loop())
    try:
        await client.run_until_disconnected()
    finally:
        keepalive_task.cancel()
        poll_task.cancel()
        linkedin_task.cancel()
        await asyncio.gather(keepalive_task, poll_task, linkedin_task, return_exceptions=True)
        dedup.close()


if __name__ == "__main__":
    try:
        asyncio.run(main())
    except KeyboardInterrupt:
        logger.info("Stopped by user.")
