# Telegram Job Channel Reposter

Automatically watches one or more source Telegram channels and reposts new job posts to your own Telegram channel as a **clean copy** (no "Forwarded from" header), preserving formatting, links, and media/albums.

## 1. Get Telegram API Credentials

1. Go to [https://my.telegram.org](https://my.telegram.org) and log in with your prun devhone number.
2. Click **API development tools**.
3. Create an app (any app title/short name, e.g. `JobReposter`).
4. Copy your **App api_id** and **App api_hash**.

## 2. Configure `.env`

Copy `.env.example` to `.env` and fill in your values:

```powershell
Copy-Item .env.example .env
```

Edit `.env`:
- `API_ID` and `API_HASH`: from step 1.
- `SOURCE_CHANNELS`: the channel(s) to watch (e.g. `@hustlex_channel` or comma-separated `@chan1,@chan2`). Make sure your Telegram account has joined the source channel(s).
- `TARGET_CHANNEL`: your channel (e.g. `@my_jobs_channel` or numeric ID `-100...`). Make sure your Telegram account is an admin with permission to post messages.
- `JOB_KEYWORDS` *(optional)*: comma-separated words (e.g. `hiring,job,vacancy`). Leave blank to repost everything.
- `CUSTOM_FOOTER` *(optional)*: text added to the bottom of every post.

## 3. Run the Bot

```powershell
.\.venv\Scripts\python.exe bot.py
```

On the first run, Telethon will ask for your phone number and the login code sent to your Telegram app. After that, it saves a `.session` file so future runs start automatically without logging in again.
