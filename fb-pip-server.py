#!/usr/bin/env python3
"""Local HTTP + SQLite server for FBTube (fb-pip-player.html).

Runs strictly on 127.0.0.1:8765 using Python standard library (+ optional ffmpeg
on PATH for grabbing the 1st-second frame directly from the video stream).
Stores saved Facebook video links, playback progress, durations, custom titles,
notes, bookmarks, and local thumbnails under D:\\FBTube\\.
"""

from __future__ import annotations

import base64
import html as html_lib
import json
import mimetypes
import os
import re
import shutil
import sqlite3
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
from datetime import datetime
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any
from urllib.parse import parse_qs, quote, unquote, urlencode, urlparse

BASE_DIR = Path(__file__).resolve().parent
HTML_FILE = BASE_DIR / "fb-pip-player.html"
DB_FILE = BASE_DIR / "fb-pip-videos.db"
THUMB_DIR = BASE_DIR / "thumbnails"
HOST = os.environ.get("FBTUBE_HOST", "127.0.0.1")
PORT = int(os.environ.get("FBTUBE_PORT", "8765"))
MAX_BODY_BYTES = 3 * 1024 * 1024  # 3 MiB (allows canvas thumbnail upload)
MAX_THUMB_BYTES = 2 * 1024 * 1024

DEFAULT_HREF = "https://www.facebook.com/reel/1126940206781217/"
DEFAULT_EMBED = (
    "https://www.facebook.com/plugins/video.php?"
    "height=476&href=https%3A%2F%2Fwww.facebook.com%2Freel%2F1126940206781217%2F"
    "&show_text=false&width=267&t=0"
)
DEFAULT_TITLE = "Facebook Reel • 1126940206781217"

BROWSER_UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)
FFMPEG_BIN = shutil.which("ffmpeg")

DB_LOCK = threading.Lock()
ENRICHING_IDS: set[int] = set()
ENRICH_LOCK = threading.Lock()
PENDING_THUMB_DELETE: dict[str, float] = {}
PENDING_LOCK = threading.Lock()


def now_str() -> str:
    return datetime.now().strftime("%Y-%m-%d %H:%M:%S")


def is_allowed_host(host: str, domains: tuple[str, ...]) -> bool:
    h = (host or "").lower().rstrip(".")
    return any(h == d or h.endswith(f".{d}") for d in domains)


def is_valid_facebook_url(raw: str) -> bool:
    try:
        parsed = urlparse(raw.strip())
        if parsed.scheme not in ("http", "https"):
            return False
        if not is_allowed_host(parsed.hostname or "", ("facebook.com", "fb.watch")):
            return False
        if parsed.username or parsed.password or parsed.port:
            return False
        return True
    except ValueError:
        return False


def is_valid_media_url(raw: str) -> bool:
    try:
        parsed = urlparse(raw.strip())
        if parsed.scheme != "https":
            return False
        if not is_allowed_host(parsed.hostname or "", ("fbcdn.net", "facebook.com")):
            return False
        if parsed.username or parsed.password or parsed.port:
            return False
        return True
    except ValueError:
        return False


def normalize_canonical_url(raw: str) -> str:
    parsed = urlparse(raw.strip())
    scheme = "https"
    netloc = (parsed.hostname or "www.facebook.com").lower()
    if netloc in ("m.facebook.com", "mbasic.facebook.com", "web.facebook.com"):
        netloc = "www.facebook.com"
    path = parsed.path or "/"

    reel_match = re.search(r"/reel/(\d+)", path, re.IGNORECASE)
    if reel_match:
        return f"https://www.facebook.com/reel/{reel_match.group(1)}/"

    video_match = re.search(r"/videos/(?:[^/]+/)?(\d+)", path, re.IGNORECASE)
    if video_match:
        return f"https://www.facebook.com{path.rstrip('/')}/"

    qs = parse_qs(parsed.query)
    if path.rstrip("/") == "/watch" and "v" in qs and qs["v"]:
        return f"https://www.facebook.com/watch/?v={qs['v'][0]}"

    clean = f"{scheme}://{netloc}{path}"
    if parsed.query:
        kept = {k: v[0] for k, v in qs.items() if k in ("v", "story_fbid", "id") and v}
        if kept:
            clean = f"{clean}?{urlencode(kept)}"
    return clean


def build_plugin_embed_url(canonical_url: str, width: int, height: int, start_sec: int = 0) -> str:
    params = {
        "width": str(clamp_int(width, 560, 100, 4096)),
        "height": str(clamp_int(height, 314, 100, 4096)),
        "href": canonical_url,
        "show_text": "false",
        "t": str(max(0, int(start_sec))),
    }
    return f"https://www.facebook.com/plugins/video.php?{urlencode(params)}"


def derive_default_title(canonical_url: str) -> str:
    try:
        parsed = urlparse(canonical_url)
        reel = re.search(r"/reel/(\d+)", parsed.path, re.IGNORECASE)
        if reel:
            return f"Facebook Reel • {reel.group(1)}"
        vid = re.search(r"/videos/(?:[^/]+/)?(\d+)", parsed.path, re.IGNORECASE)
        if vid:
            return f"Facebook Video • {vid.group(1)}"
        qs = parse_qs(parsed.query)
        if qs.get("v"):
            return f"Facebook Video • {qs['v'][0]}"
        parts = [p for p in parsed.path.split("/") if p]
        if parts:
            return f"Facebook • {' / '.join(parts[-2:])}"
    except Exception:
        pass
    return "Facebook Video"


class SafeFBRedirectHandler(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        if not is_valid_facebook_url(newurl):
            raise urllib.error.URLError("Chuyển hướng sang tên miền không hợp lệ.")
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def resolve_short_fb_url(raw_url: str) -> str:
    """Follow redirects for fb.watch and facebook.com/share/{v,r}/ links."""
    parsed = urlparse(raw_url)
    host = (parsed.hostname or "").lower()
    needs_redirect = is_allowed_host(host, ("fb.watch",)) or bool(
        re.search(r"/(?:share/[vrp]|r)/", parsed.path, re.IGNORECASE)
    )
    if not needs_redirect:
        return raw_url
    try:
        opener = urllib.request.build_opener(SafeFBRedirectHandler)
        req = urllib.request.Request(
            raw_url,
            headers={
                "User-Agent": BROWSER_UA,
                "Accept-Language": "vi-VN,vi;q=0.9,en-US;q=0.8",
                "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
                "Sec-Fetch-Site": "none",
                "Sec-Fetch-Mode": "navigate",
                "Sec-Fetch-Dest": "document",
            },
        )
        with opener.open(req, timeout=12) as resp:
            final_url = resp.geturl()
            if is_valid_facebook_url(final_url):
                return final_url
    except Exception:
        pass
    return raw_url


def parse_input_link(raw_input: str) -> dict[str, Any] | None:
    """Parse raw Facebook URL, fb.watch, share link, plugin URL, or <iframe> snippet."""
    text = (raw_input or "").strip()
    if not text:
        return None
    # Unescape common pasted escapes
    text = re.sub(r"\\([<>:./])", r"\1", text)
    if re.match(r"^<iframe\b", text, re.IGNORECASE):
        m = re.search(r'\ssrc\s*=\s*["\']([^"\']+)["\']', text, re.IGNORECASE)
        if not m:
            return None
        text = m.group(1)
    text = html_lib.unescape(text).strip()
    if not is_valid_facebook_url(text):
        return None

    parsed = urlparse(text)
    plugin = parsed.path == "/plugins/video.php"
    qs = parse_qs(parsed.query)
    if plugin:
        href_val = (qs.get("href") or [""])[0]
        if not is_valid_facebook_url(href_val):
            return None
        target_url = resolve_short_fb_url(href_val)
        width = clamp_int((qs.get("width") or [0])[0], 0, 100, 4096)
        height = clamp_int((qs.get("height") or [0])[0], 0, 100, 4096)
        t_val = clamp_int((qs.get("t") or [0])[0], 0, 0, 86400 * 7)
    else:
        target_url = resolve_short_fb_url(text)
        width = 0
        height = 0
        t_val = clamp_int((qs.get("t") or [0])[0], 0, 0, 86400 * 7)

    canonical = normalize_canonical_url(target_url)
    is_reel = "/reel/" in urlparse(canonical).path.lower()
    if width <= 0 or height <= 0:
        width, height = (267, 476) if is_reel else (560, 314)
    embed_url = build_plugin_embed_url(canonical, width, height, t_val)
    return {
        "canonical_url": canonical,
        "embed_url": embed_url,
        "width": width,
        "height": height,
        "start_sec": t_val,
    }


def clamp_int(value: Any, default: int = 0, min_val: int = 0, max_val: int = 86400 * 7) -> int:
    try:
        num = int(float(value))
    except (TypeError, ValueError):
        return default
    return max(min_val, min(max_val, num))


def _decode_json_str(raw: str) -> str:
    if not raw:
        return ""
    try:
        return json.loads(f'"{raw}"')
    except Exception:
        return html_lib.unescape(raw.replace("\\/", "/"))


def _clean_fb_title(raw_og_title: str, raw_og_desc: str = "") -> str:
    text = html_lib.unescape(raw_og_title or "").strip()
    if "|" in text:
        parts = [p.strip() for p in text.split("|") if p.strip()]
        if parts and re.search(
            r"(lượt xem|views|cảm xúc|reactions|likes|bình luận|comments)", parts[0], re.IGNORECASE
        ):
            parts = parts[1:]
        if len(parts) > 1 and len(parts[-1]) <= 40:
            parts = parts[:-1]
        text = " | ".join(parts).strip()
    if not text and raw_og_desc:
        text = html_lib.unescape(raw_og_desc).strip()

    lines = [ln.strip() for ln in re.split(r"[\r\n]+", text) if ln.strip()]
    kept: list[str] = []
    for ln in lines:
        if ln.startswith("#") or re.search(r"https?://", ln):
            continue
        if re.match(r"^\[[^\]]+\]", ln) and kept:
            continue
        kept.append(ln)
        if len(" ".join(kept)) >= 60:
            break
    out = " ".join(kept) if kept else (lines[0] if lines else text)
    out = re.sub(r"#\S+", "", out)
    out = re.sub(r"https?://\S+", "", out)
    out = re.sub(r"\s+", " ", out).strip(" -|•·")
    if out.lower() in ("facebook", "video", "log in to facebook", "đăng nhập facebook"):
        return ""
    return out[:180]


def _fetch_html(url: str, timeout: int = 14) -> tuple[str, str]:
    opener = urllib.request.build_opener(SafeFBRedirectHandler)
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": BROWSER_UA,
            "Accept-Language": "vi-VN,vi;q=0.9,en-US;q=0.8,en;q=0.7",
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
            "Sec-Fetch-Site": "none",
            "Sec-Fetch-Mode": "navigate",
            "Sec-Fetch-Dest": "document",
        },
    )
    with opener.open(req, timeout=timeout) as resp:
        data = resp.read(4 * 1024 * 1024)
        return resp.geturl(), data.decode("utf-8", errors="replace")


def _extract_meta_tag(body: str, prop: str) -> str:
    m = re.search(
        r'<meta[^>]+(?:property|name)=["\']' + re.escape(prop) + r'["\'][^>]+content=["\']([^"\']+)["\']',
        body,
        re.IGNORECASE,
    )
    if not m:
        m = re.search(
            r'<meta[^>]+content=["\']([^"\']+)["\'][^>]+(?:property|name)=["\']' + re.escape(prop) + r'["\']',
            body,
            re.IGNORECASE,
        )
    return m.group(1) if m else ""


def extract_facebook_metadata(canonical_url: str, embed_url: str = "") -> dict[str, Any]:
    """Fetch title, duration, real dimensions, SD/HD MP4 stream URLs, and poster."""
    result: dict[str, Any] = {
        "title": "",
        "duration_sec": 0,
        "width": 0,
        "height": 0,
        "stream_sd_url": "",
        "stream_hd_url": "",
        "poster_url": "",
    }

    def parse_body(body: str) -> None:
        if not result["title"]:
            og_title = _extract_meta_tag(body, "og:title")
            og_desc = _extract_meta_tag(body, "og:description")
            cleaned = _clean_fb_title(og_title, og_desc)
            if cleaned:
                result["title"] = cleaned

        if not result["stream_sd_url"]:
            for key in ("browser_native_sd_url", "sd_src_no_ratelimit", "sd_src", "playable_url"):
                m = re.search(rf'"{key}"\s*:\s*"([^"]+)"', body)
                if m:
                    candidate = _decode_json_str(m.group(1))
                    if is_valid_media_url(candidate):
                        result["stream_sd_url"] = candidate
                        break

        if not result["stream_hd_url"]:
            for key in ("browser_native_hd_url", "hd_src_no_ratelimit", "hd_src", "playable_url_quality_hd"):
                m = re.search(rf'"{key}"\s*:\s*"([^"]+)"', body)
                if m:
                    candidate = _decode_json_str(m.group(1))
                    if is_valid_media_url(candidate):
                        result["stream_hd_url"] = candidate
                        break

        if not result["duration_sec"]:
            m_ms = re.search(r'"playable_duration_in_ms"\s*:\s*(\d+)', body)
            if m_ms:
                result["duration_sec"] = clamp_int(int(m_ms.group(1)) / 1000.0, 0, 0, 86400 * 7)
            else:
                m_s = re.search(r'"length_in_second"\s*:\s*([0-9.]+)', body)
                if m_s:
                    result["duration_sec"] = clamp_int(float(m_s.group(1)), 0, 0, 86400 * 7)

        if not result["poster_url"]:
            m_pt = re.search(r'"preferred_thumbnail"\s*:\s*\{[^}]*?"uri"\s*:\s*"([^"]+)"', body)
            if m_pt:
                cand = _decode_json_str(m_pt.group(1))
                if is_valid_media_url(cand):
                    result["poster_url"] = cand
                    dim_m = re.search(r"cstp=mx(\d+)x(\d+)", cand)
                    if dim_m and not result["width"]:
                        result["width"] = clamp_int(dim_m.group(1), 0, 100, 4096)
                        result["height"] = clamp_int(dim_m.group(2), 0, 100, 4096)
            if not result["poster_url"]:
                og_img = html_lib.unescape(_extract_meta_tag(body, "og:image") or _extract_meta_tag(body, "twitter:image"))
                if og_img and is_valid_media_url(og_img):
                    result["poster_url"] = og_img

        if not result["width"] or not result["height"]:
            mw = re.search(r'"original_width"\s*:\s*(\d+)', body)
            mh = re.search(r'"original_height"\s*:\s*(\d+)', body)
            if mw and mh:
                result["width"] = clamp_int(mw.group(1), 0, 100, 4096)
                result["height"] = clamp_int(mh.group(1), 0, 100, 4096)

    if is_valid_facebook_url(canonical_url):
        try:
            _, body = _fetch_html(canonical_url, timeout=12)
            parse_body(body)
        except Exception:
            pass

    # Fallback: plugin embed HTML often exposes sd_src/hd_src/original_width/height
    if (not result["stream_sd_url"] and not result["stream_hd_url"]) or not result["width"]:
        plugin_url = embed_url or build_plugin_embed_url(canonical_url, 560, 314, 0)
        if is_valid_facebook_url(plugin_url):
            try:
                _, pbody = _fetch_html(plugin_url, timeout=12)
                parse_body(pbody)
            except Exception:
                pass

    return result


def capture_thumbnail(video_id: int, stream_url: str, poster_url: str, seek_sec: float = 1.0) -> str:
    """Grab frame at seek_sec (default 1st second) using ffmpeg; fallback to poster_url."""
    THUMB_DIR.mkdir(parents=True, exist_ok=True)
    filename = f"video_{video_id}.jpg"
    dest = THUMB_DIR / filename
    tmp = THUMB_DIR / f".video_{video_id}_{int(time.time() * 1000)}.tmp.jpg"

    def run_ffmpeg_at(sec: float) -> bool:
        if not FFMPEG_BIN or not stream_url or not is_valid_media_url(stream_url):
            return False
        cmd = [
            FFMPEG_BIN,
            "-y",
            "-loglevel",
            "error",
            "-rw_timeout",
            "15000000",
            "-protocol_whitelist",
            "https,http,tcp,tls,crypto",
            "-user_agent",
            BROWSER_UA,
            "-ss",
            f"{max(0.0, sec):.2f}",
            "-i",
            stream_url,
            "-frames:v",
            "1",
            "-vf",
            "scale='min(640,iw)':-2",
            "-q:v",
            "3",
            str(tmp),
        ]
        try:
            proc = subprocess.run(cmd, capture_output=True, text=True, timeout=22)
            return proc.returncode == 0 and tmp.is_file() and tmp.stat().st_size > 1000
        except Exception:
            return False

    try:
        saved = run_ffmpeg_at(seek_sec)
        if not saved and seek_sec > 0:
            saved = run_ffmpeg_at(0.0)
        if saved:
            os.replace(tmp, dest)
            return filename
    finally:
        if tmp.exists():
            try:
                tmp.unlink()
            except OSError:
                pass

    # Fallback: download og:image / preferred_thumbnail poster
    if poster_url and is_valid_media_url(poster_url):
        try:
            req = urllib.request.Request(poster_url, headers={"User-Agent": BROWSER_UA})
            with urllib.request.urlopen(req, timeout=12) as resp:
                ctype = (resp.headers.get("Content-Type") or "").lower()
                if "image/" in ctype:
                    data = resp.read(MAX_THUMB_BYTES + 1)
                    if 1000 < len(data) <= MAX_THUMB_BYTES:
                        tmp.write_bytes(data)
                        os.replace(tmp, dest)
                        return filename
        except Exception:
            if tmp.exists():
                try:
                    tmp.unlink()
                except OSError:
                    pass

    return filename if dest.is_file() else ""


def get_conn() -> sqlite3.Connection:
    conn = sqlite3.connect(str(DB_FILE), timeout=10.0)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA foreign_keys = ON;")
    conn.execute("PRAGMA journal_mode = WAL;")
    return conn


def init_db() -> None:
    THUMB_DIR.mkdir(parents=True, exist_ok=True)
    with DB_LOCK:
        conn = get_conn()
        try:
            conn.executescript(
                """
                CREATE TABLE IF NOT EXISTS videos (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    canonical_url TEXT NOT NULL UNIQUE,
                    embed_url TEXT NOT NULL,
                    title TEXT NOT NULL,
                    width INTEGER NOT NULL DEFAULT 267,
                    height INTEGER NOT NULL DEFAULT 476,
                    position_sec INTEGER NOT NULL DEFAULT 0,
                    duration_sec INTEGER NOT NULL DEFAULT 0,
                    completed INTEGER NOT NULL DEFAULT 0,
                    notes TEXT NOT NULL DEFAULT '',
                    thumbnail_file TEXT NOT NULL DEFAULT '',
                    stream_sd_url TEXT NOT NULL DEFAULT '',
                    stream_hd_url TEXT NOT NULL DEFAULT '',
                    stream_fetched_at TEXT NOT NULL DEFAULT '',
                    title_custom INTEGER NOT NULL DEFAULT 0,
                    created_at TEXT NOT NULL,
                    updated_at TEXT NOT NULL,
                    last_played_at TEXT NOT NULL
                );

                CREATE TABLE IF NOT EXISTS bookmarks (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    video_id INTEGER NOT NULL,
                    position_sec INTEGER NOT NULL,
                    label TEXT NOT NULL DEFAULT '',
                    created_at TEXT NOT NULL,
                    FOREIGN KEY (video_id) REFERENCES videos(id) ON DELETE CASCADE
                );

                CREATE INDEX IF NOT EXISTS idx_videos_last_played
                    ON videos(last_played_at DESC);
                CREATE INDEX IF NOT EXISTS idx_bookmarks_video
                    ON bookmarks(video_id, position_sec ASC);
                """
            )
            # Safe idempotent column migrations for existing DB files
            existing_cols = {
                row["name"] for row in conn.execute("PRAGMA table_info(videos)").fetchall()
            }
            migrations = [
                ("thumbnail_file", "TEXT NOT NULL DEFAULT ''"),
                ("stream_sd_url", "TEXT NOT NULL DEFAULT ''"),
                ("stream_hd_url", "TEXT NOT NULL DEFAULT ''"),
                ("stream_fetched_at", "TEXT NOT NULL DEFAULT ''"),
                ("title_custom", "INTEGER NOT NULL DEFAULT 0"),
            ]
            for col_name, col_def in migrations:
                if col_name not in existing_cols:
                    conn.execute(f"ALTER TABLE videos ADD COLUMN {col_name} {col_def}")

            count = conn.execute("SELECT COUNT(*) FROM videos").fetchone()[0]
            if count == 0:
                ts = now_str()
                conn.execute(
                    """
                    INSERT INTO videos (
                        canonical_url, embed_url, title, width, height,
                        position_sec, duration_sec, completed, notes,
                        created_at, updated_at, last_played_at
                    ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                    """,
                    (
                        DEFAULT_HREF,
                        DEFAULT_EMBED,
                        DEFAULT_TITLE,
                        267,
                        476,
                        0,
                        0,
                        0,
                        "",
                        ts,
                        ts,
                        ts,
                    ),
                )
            conn.commit()
        finally:
            conn.close()


def serialize_video(row: sqlite3.Row, bookmarks: list[dict[str, Any]]) -> dict[str, Any]:
    item = dict(row)
    item["completed"] = bool(item.get("completed"))
    item["title_custom"] = bool(item.get("title_custom"))
    item["bookmarks"] = bookmarks
    tfile = str(item.get("thumbnail_file") or "").strip()
    if tfile and (THUMB_DIR / tfile).is_file():
        mtime = int((THUMB_DIR / tfile).stat().st_mtime)
        item["thumbnail_url"] = f"/api/thumbnails/{quote(tfile)}?v={mtime}"
    else:
        item["thumbnail_url"] = ""
    with ENRICH_LOCK:
        item["enriching"] = int(item["id"]) in ENRICHING_IDS
    return item


def fetch_video_row(conn: sqlite3.Connection, video_id: int) -> dict[str, Any] | None:
    row = conn.execute("SELECT * FROM videos WHERE id = ?", (video_id,)).fetchone()
    if not row:
        return None
    bms = conn.execute(
        "SELECT id, video_id, position_sec, label, created_at FROM bookmarks WHERE video_id = ? ORDER BY position_sec ASC, id ASC",
        (video_id,),
    ).fetchall()
    return serialize_video(row, [dict(b) for b in bms])


def fetch_all_videos(conn: sqlite3.Connection) -> list[dict[str, Any]]:
    rows = conn.execute("SELECT * FROM videos ORDER BY last_played_at DESC, id DESC").fetchall()
    bm_rows = conn.execute(
        "SELECT id, video_id, position_sec, label, created_at FROM bookmarks ORDER BY position_sec ASC, id ASC"
    ).fetchall()
    bm_map: dict[int, list[dict[str, Any]]] = {}
    for bm in bm_rows:
        d = dict(bm)
        bm_map.setdefault(d["video_id"], []).append(d)
    return [serialize_video(row, bm_map.get(row["id"], [])) for row in rows]


def enrich_video_sync(
    video_id: int,
    *,
    refresh_thumb: bool = True,
    seek_sec: float = 1.0,
    force_title: bool = False,
) -> dict[str, Any] | None:
    """Fetch metadata, stream URLs, and 1st-second frame for a video row."""
    with ENRICH_LOCK:
        ENRICHING_IDS.add(video_id)
    try:
        with DB_LOCK:
            conn = get_conn()
            try:
                row = conn.execute("SELECT * FROM videos WHERE id = ?", (video_id,)).fetchone()
                if not row:
                    return None
                canonical_url = row["canonical_url"]
                embed_url = row["embed_url"]
                cur_title = row["title"]
                cur_title_custom = bool(row["title_custom"])
                cur_dur = int(row["duration_sec"] or 0)
                cur_w = int(row["width"] or 560)
                cur_h = int(row["height"] or 314)
                cur_thumb = str(row["thumbnail_file"] or "")
            finally:
                conn.close()

        meta = extract_facebook_metadata(canonical_url, embed_url)
        thumb_file = cur_thumb
        need_thumb = refresh_thumb or not (cur_thumb and (THUMB_DIR / cur_thumb).is_file())
        if need_thumb:
            grab_url = meta["stream_sd_url"] or meta["stream_hd_url"]
            captured = capture_thumbnail(video_id, grab_url, meta["poster_url"], seek_sec=seek_sec)
            if captured:
                thumb_file = captured

        new_title = cur_title
        looks_generic = cur_title.startswith("Facebook Reel •") or cur_title.startswith("Facebook Video •") or cur_title.startswith("Facebook •")
        if meta["title"] and (force_title or (not cur_title_custom and looks_generic)):
            new_title = meta["title"]

        new_dur = meta["duration_sec"] if meta["duration_sec"] > 0 else cur_dur
        new_w = meta["width"] if meta["width"] > 0 else cur_w
        new_h = meta["height"] if meta["height"] > 0 else cur_h
        new_embed = build_plugin_embed_url(canonical_url, new_w, new_h, 0)
        ts = now_str()

        with DB_LOCK:
            conn = get_conn()
            try:
                conn.execute(
                    """
                    UPDATE videos
                    SET title = ?, embed_url = ?, width = ?, height = ?,
                        duration_sec = ?, thumbnail_file = ?,
                        stream_sd_url = ?, stream_hd_url = ?, stream_fetched_at = ?,
                        title_custom = ?, updated_at = ?
                    WHERE id = ?
                    """,
                    (
                        new_title,
                        new_embed,
                        new_w,
                        new_h,
                        new_dur,
                        thumb_file,
                        meta["stream_sd_url"],
                        meta["stream_hd_url"],
                        ts if (meta["stream_sd_url"] or meta["stream_hd_url"]) else "",
                        0 if force_title else int(cur_title_custom),
                        ts,
                        video_id,
                    ),
                )
                conn.commit()
                return fetch_video_row(conn, video_id)
            finally:
                conn.close()
    finally:
        with ENRICH_LOCK:
            ENRICHING_IDS.discard(video_id)


def start_background_backfill() -> None:
    """Enrich existing videos missing thumbnails or streams in a background thread."""
    def worker() -> None:
        with DB_LOCK:
            conn = get_conn()
            try:
                rows = conn.execute(
                    "SELECT id, thumbnail_file, stream_sd_url, stream_hd_url FROM videos ORDER BY last_played_at DESC"
                ).fetchall()
            finally:
                conn.close()
        for r in rows:
            tfile = str(r["thumbnail_file"] or "")
            missing_thumb = not (tfile and (THUMB_DIR / tfile).is_file())
            missing_stream = not (r["stream_sd_url"] or r["stream_hd_url"])
            if missing_thumb or missing_stream:
                try:
                    enrich_video_sync(int(r["id"]), refresh_thumb=missing_thumb, seek_sec=1.0)
                except Exception:
                    pass

    threading.Thread(target=worker, name="fbtube-backfill", daemon=True).start()


def schedule_thumb_delete(filename: str, delay_sec: float = 45.0) -> None:
    if not filename or not re.fullmatch(r"video_\d+\.(?:jpg|jpeg|png|webp)", filename):
        return
    token = time.time() + delay_sec
    with PENDING_LOCK:
        PENDING_THUMB_DELETE[filename] = token

    def cleanup() -> None:
        time.sleep(delay_sec)
        with PENDING_LOCK:
            if PENDING_THUMB_DELETE.get(filename) != token:
                return
            PENDING_THUMB_DELETE.pop(filename, None)
        path = THUMB_DIR / filename
        if path.is_file():
            try:
                path.unlink()
            except OSError:
                pass

    threading.Thread(target=cleanup, daemon=True).start()


def cancel_thumb_delete(filename: str) -> None:
    if not filename:
        return
    with PENDING_LOCK:
        PENDING_THUMB_DELETE.pop(filename, None)


class FBTubeHandler(BaseHTTPRequestHandler):
    server_version = "FBTubeSQLite/2.0"

    def log_message(self, format: str, *args: Any) -> None:
        sys.stdout.write(f"[{now_str()}] {format % args}\n")
        sys.stdout.flush()

    def send_json(self, payload: Any, status: int = HTTPStatus.OK) -> None:
        raw = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(raw)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.end_headers()
        self.wfile.write(raw)

    def send_error_json(self, message: str, status: int = HTTPStatus.BAD_REQUEST) -> None:
        self.send_json({"ok": False, "error": message}, status=status)

    def read_json_body(self) -> dict[str, Any] | None:
        try:
            length = int(self.headers.get("Content-Length", "0"))
        except ValueError:
            self.send_error_json("Content-Length không hợp lệ.", HTTPStatus.BAD_REQUEST)
            return None
        if length < 0 or length > MAX_BODY_BYTES:
            self.send_error_json("Kích thước dữ liệu vượt giới hạn.", HTTPStatus.REQUEST_ENTITY_TOO_LARGE)
            return None
        raw = self.rfile.read(length) if length > 0 else b"{}"
        try:
            data = json.loads(raw.decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError):
            self.send_error_json("JSON không hợp lệ.", HTTPStatus.BAD_REQUEST)
            return None
        if not isinstance(data, dict):
            self.send_error_json("Dữ liệu JSON phải là object.", HTTPStatus.BAD_REQUEST)
            return None
        return data

    def do_GET(self) -> None:
        parsed = urlparse(self.path)
        path = unquote(parsed.path)

        if path in ("/", "/index.html", "/fb-pip-player.html"):
            if not HTML_FILE.is_file():
                self.send_error_json("Không tìm thấy fb-pip-player.html.", HTTPStatus.NOT_FOUND)
                return
            raw = HTML_FILE.read_bytes()
            ctype, _ = mimetypes.guess_type(str(HTML_FILE))
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", f"{ctype or 'text/html'}; charset=utf-8")
            self.send_header("Content-Length", str(len(raw)))
            self.send_header("Cache-Control", "no-store")
            self.send_header("X-Content-Type-Options", "nosniff")
            self.send_header("Referrer-Policy", "no-referrer")
            self.end_headers()
            self.wfile.write(raw)
            return

        if path == "/favicon.ico":
            self.send_response(HTTPStatus.NO_CONTENT)
            self.end_headers()
            return

        # Same-origin Range proxy fallback for Facebook MP4 (zero CORS/CORP/Referer issues)
        stream_match = re.fullmatch(r"/api/videos/(\d+)/stream", path)
        if stream_match:
            vid = int(stream_match.group(1))
            qs = parse_qs(parsed.query)
            qual = (qs.get("q") or ["hd"])[0].lower()
            with DB_LOCK:
                conn = get_conn()
                try:
                    row = conn.execute(
                        "SELECT stream_sd_url, stream_hd_url FROM videos WHERE id = ?", (vid,)
                    ).fetchone()
                finally:
                    conn.close()
            if not row:
                self.send_error_json("Không tìm thấy video.", HTTPStatus.NOT_FOUND)
                return
            sd_url = str(row["stream_sd_url"] or "")
            hd_url = str(row["stream_hd_url"] or "")
            target_url = (sd_url or hd_url) if qual == "sd" else (hd_url or sd_url)
            if not target_url or not is_valid_media_url(target_url):
                self.send_error_json("Video chưa có luồng MP4.", HTTPStatus.NOT_FOUND)
                return

            req_headers = {"User-Agent": BROWSER_UA}
            range_hdr = self.headers.get("Range")
            if range_hdr:
                req_headers["Range"] = range_hdr
            try:
                upstream_req = urllib.request.Request(target_url, headers=req_headers)
                with urllib.request.urlopen(upstream_req, timeout=20) as resp:
                    self.send_response(resp.status)
                    for hdr in ("Content-Type", "Content-Length", "Content-Range", "Accept-Ranges", "ETag"):
                        val = resp.headers.get(hdr)
                        if val:
                            self.send_header(hdr, val)
                    if not resp.headers.get("Accept-Ranges"):
                        self.send_header("Accept-Ranges", "bytes")
                    self.send_header("Cache-Control", "no-store")
                    self.send_header("X-Content-Type-Options", "nosniff")
                    self.end_headers()
                    while True:
                        chunk = resp.read(128 * 1024)
                        if not chunk:
                            break
                        self.wfile.write(chunk)
            except urllib.error.HTTPError as e:
                if e.code == 416:
                    self.send_response(416)
                    cr = e.headers.get("Content-Range")
                    if cr:
                        self.send_header("Content-Range", cr)
                    self.end_headers()
                else:
                    try:
                        self.send_error_json(f"Lỗi luồng FB: HTTP {e.code}", HTTPStatus.BAD_GATEWAY)
                    except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
                        pass
            except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
                # Normal when browser cancels a Range request during seeking
                pass
            except Exception as e:
                try:
                    self.send_error_json(f"Lỗi phát luồng: {e}", HTTPStatus.BAD_GATEWAY)
                except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
                    pass
            return

        # Serve local cached thumbnails safely
        thumb_match = re.fullmatch(r"/api/thumbnails/([a-zA-Z0-9_.-]+)", path)
        if thumb_match:
            fname = thumb_match.group(1)
            if not re.fullmatch(r"video_\d+\.(?:jpg|jpeg|png|webp)", fname):
                self.send_error_json("Tên ảnh không hợp lệ.", HTTPStatus.BAD_REQUEST)
                return
            target = (THUMB_DIR / fname).resolve()
            if target.parent != THUMB_DIR.resolve() or not target.is_file():
                self.send_error_json("Không tìm thấy ảnh.", HTTPStatus.NOT_FOUND)
                return
            raw = target.read_bytes()
            ctype, _ = mimetypes.guess_type(str(target))
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", ctype or "image/jpeg")
            self.send_header("Content-Length", str(len(raw)))
            self.send_header("Cache-Control", "public, max-age=86400")
            self.send_header("X-Content-Type-Options", "nosniff")
            self.end_headers()
            self.wfile.write(raw)
            return

        if path == "/api/health":
            with DB_LOCK:
                conn = get_conn()
                try:
                    count = conn.execute("SELECT COUNT(*) FROM videos").fetchone()[0]
                    bm_count = conn.execute("SELECT COUNT(*) FROM bookmarks").fetchone()[0]
                finally:
                    conn.close()
            self.send_json(
                {
                    "ok": True,
                    "db_file": str(DB_FILE),
                    "video_count": count,
                    "bookmark_count": bm_count,
                    "has_ffmpeg": bool(FFMPEG_BIN),
                }
            )
            return

        if path == "/api/videos":
            with DB_LOCK:
                conn = get_conn()
                try:
                    videos = fetch_all_videos(conn)
                finally:
                    conn.close()
            self.send_json({"ok": True, "videos": videos, "has_ffmpeg": bool(FFMPEG_BIN)})
            return

        if path == "/api/export":
            with DB_LOCK:
                conn = get_conn()
                try:
                    videos = fetch_all_videos(conn)
                finally:
                    conn.close()
            raw = json.dumps(
                {"exported_at": now_str(), "db_file": DB_FILE.name, "videos": videos},
                ensure_ascii=False,
                indent=2,
            ).encode("utf-8")
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Disposition", 'attachment; filename="fbtube-history-backup.json"')
            self.send_header("Content-Length", str(len(raw)))
            self.send_header("X-Content-Type-Options", "nosniff")
            self.end_headers()
            self.wfile.write(raw)
            return

        self.send_error_json("Không tìm thấy đường dẫn.", HTTPStatus.NOT_FOUND)

    def do_POST(self) -> None:
        parsed = urlparse(self.path)
        path = unquote(parsed.path)

        # Upsert video by canonical URL (supports raw_input with URL, fb.watch, share, or <iframe>)
        if path == "/api/videos":
            body = self.read_json_body()
            if body is None:
                return

            raw_input = str(body.get("raw_input") or "").strip()
            if raw_input:
                parsed_link = parse_input_link(raw_input)
                if not parsed_link:
                    self.send_error_json("Link Facebook hoặc mã <iframe> không hợp lệ.")
                    return
                canonical = parsed_link["canonical_url"]
                raw_embed = parsed_link["embed_url"]
                width = clamp_int(body.get("width"), parsed_link["width"], 100, 4096)
                height = clamp_int(body.get("height"), parsed_link["height"], 100, 4096)
                start_sec = parsed_link["start_sec"]
            else:
                raw_href = str(body.get("href") or body.get("canonical_url") or "").strip()
                raw_embed = str(body.get("embed_url") or "").strip()
                if not is_valid_facebook_url(raw_href):
                    self.send_error_json("URL video Facebook không hợp lệ.")
                    return
                resolved_href = resolve_short_fb_url(raw_href)
                canonical = normalize_canonical_url(resolved_href)
                width = clamp_int(body.get("width"), 560, 100, 4096)
                height = clamp_int(body.get("height"), 314, 100, 4096)
                if not raw_embed or not is_valid_facebook_url(raw_embed):
                    raw_embed = build_plugin_embed_url(canonical, width, height, 0)
                start_sec = 0

            supplied_title = str(body.get("title") or "").strip()[:240]
            has_custom_title = bool(body.get("title_custom") and supplied_title)
            title = supplied_title or derive_default_title(canonical)
            touch_played = bool(body.get("touch_played", True))
            should_resolve = bool(body.get("resolve", True))
            ts = now_str()
            created_new = False

            with DB_LOCK:
                conn = get_conn()
                try:
                    existing = conn.execute(
                        "SELECT * FROM videos WHERE canonical_url = ?", (canonical,)
                    ).fetchone()
                    if existing:
                        vid = int(existing["id"])
                        new_pos = (
                            clamp_int(body.get("position_sec"), existing["position_sec"])
                            if "position_sec" in body and body.get("position_sec") is not None
                            else existing["position_sec"]
                        )
                        new_dur = (
                            clamp_int(body.get("duration_sec"), existing["duration_sec"])
                            if "duration_sec" in body and body.get("duration_sec") is not None
                            else existing["duration_sec"]
                        )
                        new_title = (
                            supplied_title
                            if body.get("overwrite_title") and supplied_title
                            else existing["title"]
                        )
                        new_completed = (
                            int(bool(body["completed"]))
                            if "completed" in body and body["completed"] is not None
                            else existing["completed"]
                        )
                        new_notes = (
                            str(body["notes"])[:2000]
                            if "notes" in body and body["notes"] is not None
                            else existing["notes"]
                        )
                        last_played = ts if touch_played else existing["last_played_at"]
                        conn.execute(
                            """
                            UPDATE videos
                            SET title = ?, position_sec = ?, duration_sec = ?,
                                completed = ?, notes = ?, updated_at = ?, last_played_at = ?
                            WHERE id = ?
                            """,
                            (new_title, new_pos, new_dur, new_completed, new_notes, ts, last_played, vid),
                        )
                        need_enrich = not (
                            existing["thumbnail_file"]
                            and (THUMB_DIR / existing["thumbnail_file"]).is_file()
                            and (existing["stream_sd_url"] or existing["stream_hd_url"])
                        )
                    else:
                        created_new = True
                        new_pos = clamp_int(body.get("position_sec"), start_sec)
                        new_dur = clamp_int(body.get("duration_sec"), 0)
                        new_completed = int(bool(body.get("completed", False)))
                        new_notes = str(body.get("notes") or "")[:2000]
                        cur = conn.execute(
                            """
                            INSERT INTO videos (
                                canonical_url, embed_url, title, width, height,
                                position_sec, duration_sec, completed, notes,
                                title_custom, created_at, updated_at, last_played_at
                            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                            """,
                            (
                                canonical,
                                raw_embed,
                                title,
                                width,
                                height,
                                new_pos,
                                new_dur,
                                new_completed,
                                new_notes,
                                int(has_custom_title),
                                ts,
                                ts,
                                ts,
                            ),
                        )
                        vid = int(cur.lastrowid)
                        need_enrich = True
                    conn.commit()
                    item = fetch_video_row(conn, vid)
                finally:
                    conn.close()

            if should_resolve and need_enrich:
                enriched = enrich_video_sync(vid, refresh_thumb=True, seek_sec=1.0)
                if enriched:
                    item = enriched

            self.send_json({"ok": True, "video": item, "created": created_new})
            return

        # Restore previously deleted video snapshot (Undo delete)
        if path == "/api/videos/restore":
            body = self.read_json_body()
            if body is None:
                return
            canonical = str(body.get("canonical_url") or "").strip()
            if not is_valid_facebook_url(canonical):
                self.send_error_json("Dữ liệu khôi phục không hợp lệ.")
                return
            embed_url = str(body.get("embed_url") or "").strip()
            if not is_valid_facebook_url(embed_url):
                embed_url = build_plugin_embed_url(canonical, body.get("width", 560), body.get("height", 314))
            thumb_file = str(body.get("thumbnail_file") or "").strip()
            if thumb_file and not re.fullmatch(r"video_\d+\.(?:jpg|jpeg|png|webp)", thumb_file):
                thumb_file = ""
            cancel_thumb_delete(thumb_file)
            ts = now_str()
            with DB_LOCK:
                conn = get_conn()
                try:
                    existing = conn.execute("SELECT id FROM videos WHERE canonical_url = ?", (canonical,)).fetchone()
                    if existing:
                        item = fetch_video_row(conn, int(existing["id"]))
                        self.send_json({"ok": True, "video": item})
                        return
                    cur = conn.execute(
                        """
                        INSERT INTO videos (
                            canonical_url, embed_url, title, width, height,
                            position_sec, duration_sec, completed, notes,
                            thumbnail_file, stream_sd_url, stream_hd_url, stream_fetched_at,
                            title_custom, created_at, updated_at, last_played_at
                        ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                        """,
                        (
                            canonical,
                            embed_url,
                            str(body.get("title") or derive_default_title(canonical))[:240],
                            clamp_int(body.get("width"), 560, 100, 4096),
                            clamp_int(body.get("height"), 314, 100, 4096),
                            clamp_int(body.get("position_sec"), 0),
                            clamp_int(body.get("duration_sec"), 0),
                            int(bool(body.get("completed", False))),
                            str(body.get("notes") or "")[:2000],
                            thumb_file,
                            str(body.get("stream_sd_url") or ""),
                            str(body.get("stream_hd_url") or ""),
                            str(body.get("stream_fetched_at") or ""),
                            int(bool(body.get("title_custom", False))),
                            str(body.get("created_at") or ts),
                            ts,
                            str(body.get("last_played_at") or ts),
                        ),
                    )
                    vid = int(cur.lastrowid)
                    for bm in body.get("bookmarks") or []:
                        if isinstance(bm, dict):
                            conn.execute(
                                "INSERT INTO bookmarks (video_id, position_sec, label, created_at) VALUES (?, ?, ?, ?)",
                                (
                                    vid,
                                    clamp_int(bm.get("position_sec"), 0),
                                    str(bm.get("label") or "")[:120],
                                    str(bm.get("created_at") or ts),
                                ),
                            )
                    conn.commit()
                    item = fetch_video_row(conn, vid)
                finally:
                    conn.close()
            self.send_json({"ok": True, "video": item})
            return

        # Resolve / refresh metadata, MP4 stream URLs, and 1st-second thumbnail
        resolve_match = re.fullmatch(r"/api/videos/(\d+)/resolve", path)
        if resolve_match:
            vid = int(resolve_match.group(1))
            body = self.read_json_body()
            if body is None:
                return
            refresh_thumb = bool(body.get("refresh_thumb", True))
            force_title = bool(body.get("force_title", False))
            seek_sec = max(0.0, min(60.0, float(body.get("seek_sec", 1.0) or 1.0)))
            item = enrich_video_sync(vid, refresh_thumb=refresh_thumb, seek_sec=seek_sec, force_title=force_title)
            if not item:
                self.send_error_json("Không tìm thấy video.", HTTPStatus.NOT_FOUND)
                return
            self.send_json({"ok": True, "video": item})
            return

        # Upload custom thumbnail captured from <video> canvas
        thumb_post_match = re.fullmatch(r"/api/videos/(\d+)/thumbnail", path)
        if thumb_post_match:
            vid = int(thumb_post_match.group(1))
            body = self.read_json_body()
            if body is None:
                return
            data_url = str(body.get("data_url") or "")
            m = re.match(r"^data:image/(jpeg|jpg|png|webp);base64,([A-Za-z0-9+/=\s]+)$", data_url)
            if not m:
                self.send_error_json("Dữ liệu ảnh chụp không hợp lệ.")
                return
            ext = "jpg" if m.group(1) in ("jpeg", "jpg") else m.group(1)
            try:
                raw_img = base64.b64decode(m.group(2), validate=False)
            except Exception:
                self.send_error_json("Không giải mã được dữ liệu ảnh.")
                return
            if not (200 < len(raw_img) <= MAX_THUMB_BYTES):
                self.send_error_json("Kích thước ảnh không hợp lệ.")
                return
            THUMB_DIR.mkdir(parents=True, exist_ok=True)
            fname = f"video_{vid}.{ext}"
            tmp = THUMB_DIR / f".{fname}.tmp"
            dest = THUMB_DIR / fname
            with DB_LOCK:
                conn = get_conn()
                try:
                    exists = conn.execute("SELECT id, thumbnail_file FROM videos WHERE id = ?", (vid,)).fetchone()
                    if not exists:
                        self.send_error_json("Không tìm thấy video.", HTTPStatus.NOT_FOUND)
                        return
                    old_file = str(exists["thumbnail_file"] or "")
                    tmp.write_bytes(raw_img)
                    os.replace(tmp, dest)
                    if old_file and old_file != fname and (THUMB_DIR / old_file).is_file():
                        try:
                            (THUMB_DIR / old_file).unlink()
                        except OSError:
                            pass
                    conn.execute(
                        "UPDATE videos SET thumbnail_file = ?, updated_at = ? WHERE id = ?",
                        (fname, now_str(), vid),
                    )
                    conn.commit()
                    item = fetch_video_row(conn, vid)
                finally:
                    conn.close()
            self.send_json({"ok": True, "video": item})
            return

        # Fast progress save endpoint (compatible with navigator.sendBeacon)
        if path == "/api/progress":
            body = self.read_json_body()
            if body is None:
                return
            vid = clamp_int(body.get("id"), 0, 0, 10_000_000)
            if vid <= 0:
                self.send_error_json("Thiếu id video hợp lệ.")
                return
            pos = clamp_int(body.get("position_sec"), 0)
            dur = body.get("duration_sec")
            completed = body.get("completed")
            touch_played = bool(body.get("touch_played", True))
            ts = now_str()
            with DB_LOCK:
                conn = get_conn()
                try:
                    existing = conn.execute(
                        "SELECT id, duration_sec, completed, last_played_at FROM videos WHERE id = ?", (vid,)
                    ).fetchone()
                    if not existing:
                        self.send_error_json("Không tìm thấy video.", HTTPStatus.NOT_FOUND)
                        return
                    new_dur = clamp_int(dur, existing["duration_sec"]) if dur is not None else existing["duration_sec"]
                    new_done = int(bool(completed)) if completed is not None else existing["completed"]
                    new_last_played = ts if touch_played else existing["last_played_at"]
                    conn.execute(
                        "UPDATE videos SET position_sec = ?, duration_sec = ?, completed = ?, updated_at = ?, last_played_at = ? WHERE id = ?",
                        (pos, new_dur, new_done, ts, new_last_played, vid),
                    )
                    conn.commit()
                    item = fetch_video_row(conn, vid)
                finally:
                    conn.close()
            self.send_json({"ok": True, "video": item})
            return

        # Add bookmark for a video
        bm_match = re.fullmatch(r"/api/videos/(\d+)/bookmarks", path)
        if bm_match:
            vid = int(bm_match.group(1))
            body = self.read_json_body()
            if body is None:
                return
            pos = clamp_int(body.get("position_sec"), 0)
            label = str(body.get("label") or "").strip()[:120]
            ts = now_str()
            with DB_LOCK:
                conn = get_conn()
                try:
                    exists = conn.execute("SELECT id FROM videos WHERE id = ?", (vid,)).fetchone()
                    if not exists:
                        self.send_error_json("Không tìm thấy video.", HTTPStatus.NOT_FOUND)
                        return
                    cur = conn.execute(
                        "INSERT INTO bookmarks (video_id, position_sec, label, created_at) VALUES (?, ?, ?, ?)",
                        (vid, pos, label, ts),
                    )
                    conn.execute("UPDATE videos SET updated_at = ? WHERE id = ?", (ts, vid))
                    conn.commit()
                    bm = dict(
                        conn.execute(
                            "SELECT id, video_id, position_sec, label, created_at FROM bookmarks WHERE id = ?",
                            (cur.lastrowid,),
                        ).fetchone()
                    )
                finally:
                    conn.close()
            self.send_json({"ok": True, "bookmark": bm}, status=HTTPStatus.CREATED)
            return

        self.send_error_json("Không tìm thấy đường dẫn.", HTTPStatus.NOT_FOUND)

    def do_PATCH(self) -> None:
        parsed = urlparse(self.path)
        path = unquote(parsed.path)
        match = re.fullmatch(r"/api/videos/(\d+)", path)
        if not match:
            self.send_error_json("Không tìm thấy đường dẫn.", HTTPStatus.NOT_FOUND)
            return

        vid = int(match.group(1))
        body = self.read_json_body()
        if body is None:
            return

        url_changed = False
        with DB_LOCK:
            conn = get_conn()
            try:
                existing = conn.execute("SELECT * FROM videos WHERE id = ?", (vid,)).fetchone()
                if not existing:
                    self.send_error_json("Không tìm thấy video.", HTTPStatus.NOT_FOUND)
                    return

                updates: list[str] = []
                params: list[Any] = []

                if "url" in body or "canonical_url" in body:
                    raw_url = str(body.get("url") if "url" in body else body.get("canonical_url") or "").strip()
                    parsed_link = parse_input_link(raw_url)
                    if not parsed_link:
                        self.send_error_json("Link Facebook hoặc mã <iframe> không hợp lệ.")
                        return
                    new_canon = parsed_link["canonical_url"]
                    if new_canon != existing["canonical_url"]:
                        dup = conn.execute(
                            "SELECT id FROM videos WHERE canonical_url = ? AND id != ?",
                            (new_canon, vid),
                        ).fetchone()
                        if dup:
                            self.send_error_json("Link Facebook này đã có trong danh sách.", HTTPStatus.CONFLICT)
                            return
                        updates.extend(["canonical_url = ?", "embed_url = ?", "stream_sd_url = ''", "stream_hd_url = ''", "stream_fetched_at = ''"])
                        params.extend([new_canon, parsed_link["embed_url"]])
                        url_changed = True

                if "title" in body and str(body["title"]).strip():
                    new_title = str(body["title"]).strip()[:240]
                    updates.append("title = ?")
                    params.append(new_title)
                    if new_title != existing["title"]:
                        updates.append("title_custom = 1")
                if "position_sec" in body:
                    updates.append("position_sec = ?")
                    params.append(clamp_int(body["position_sec"], existing["position_sec"]))
                if "duration_sec" in body:
                    updates.append("duration_sec = ?")
                    params.append(clamp_int(body["duration_sec"], existing["duration_sec"]))
                if "completed" in body:
                    updates.append("completed = ?")
                    params.append(int(bool(body["completed"])))
                if "notes" in body:
                    updates.append("notes = ?")
                    params.append(str(body["notes"] or "")[:2000])
                if "width" in body:
                    updates.append("width = ?")
                    params.append(clamp_int(body["width"], existing["width"], 100, 4096))
                if "height" in body:
                    updates.append("height = ?")
                    params.append(clamp_int(body["height"], existing["height"], 100, 4096))
                if "embed_url" in body and not url_changed:
                    raw_embed = str(body["embed_url"]).strip()
                    if not is_valid_facebook_url(raw_embed):
                        self.send_error_json("embed_url không hợp lệ.")
                        return
                    updates.append("embed_url = ?")
                    params.append(raw_embed)
                if body.get("touch_played"):
                    updates.append("last_played_at = ?")
                    params.append(now_str())

                updates.append("updated_at = ?")
                params.append(now_str())
                params.append(vid)

                conn.execute(f"UPDATE videos SET {', '.join(updates)} WHERE id = ?", params)
                conn.commit()
                item = fetch_video_row(conn, vid)
            finally:
                conn.close()

        if url_changed and body.get("resolve", True):
            enriched = enrich_video_sync(vid, refresh_thumb=True, seek_sec=1.0)
            if enriched:
                item = enriched

        self.send_json({"ok": True, "video": item})

    def do_DELETE(self) -> None:
        parsed = urlparse(self.path)
        path = unquote(parsed.path)

        vid_match = re.fullmatch(r"/api/videos/(\d+)", path)
        if vid_match:
            vid = int(vid_match.group(1))
            with DB_LOCK:
                conn = get_conn()
                try:
                    snapshot = fetch_video_row(conn, vid)
                    if not snapshot:
                        self.send_error_json("Không tìm thấy video.", HTTPStatus.NOT_FOUND)
                        return
                    conn.execute("DELETE FROM videos WHERE id = ?", (vid,))
                    conn.commit()
                finally:
                    conn.close()
            if snapshot.get("thumbnail_file"):
                schedule_thumb_delete(str(snapshot["thumbnail_file"]), delay_sec=45.0)
            self.send_json({"ok": True, "deleted": snapshot})
            return

        bm_match = re.fullmatch(r"/api/bookmarks/(\d+)", path)
        if bm_match:
            bm_id = int(bm_match.group(1))
            with DB_LOCK:
                conn = get_conn()
                try:
                    cur = conn.execute("DELETE FROM bookmarks WHERE id = ?", (bm_id,))
                    conn.commit()
                    deleted = cur.rowcount > 0
                finally:
                    conn.close()
            if not deleted:
                self.send_error_json("Không tìm thấy mốc thời gian.", HTTPStatus.NOT_FOUND)
                return
            self.send_json({"ok": True})
            return

        self.send_error_json("Không tìm thấy đường dẫn.", HTTPStatus.NOT_FOUND)


def main() -> None:
    init_db()
    start_background_backfill()
    open_browser = "--open" in sys.argv
    url = f"http://{HOST}:{PORT}/"

    server = ThreadingHTTPServer((HOST, PORT), FBTubeHandler)
    print("=" * 56)
    print("  FBTube SQLite Server đang chạy!")
    print(f"  Trang web : {url}")
    print(f"  Database  : {DB_FILE}")
    print(f"  Thumbnails: {THUMB_DIR}")
    print(f"  ffmpeg    : {FFMPEG_BIN or 'Không có (sẽ dùng og:image)'}")
    print("  Nhấn Ctrl+C để dừng máy chủ.")
    print("=" * 56)
    sys.stdout.flush()

    if open_browser:
        threading.Timer(0.6, lambda: webbrowser.open(url)).start()

    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nĐang tắt máy chủ FBTube...")
    finally:
        server.server_close()


if __name__ == "__main__":
    main()
