#!/usr/bin/env python3
"""
Feeder RSS Automation Pipeline
- Mirrors 13 EN/JA feeds with Traditional Chinese (Taiwan) title translation via Gemini API
- Mirrors 1 ZH-CN feed (藍點網) with OpenCC (s2twp) conversion (no AI quota used)
- Generates a twice-daily (06:40 & 20:40 CST) cross-category AI Digest RSS
- Publishes static XML feeds and a status dashboard to ./public for GitHub Pages
"""

import calendar
import datetime as dt
import email.utils
import hashlib
import html
import json
import os
import re
import sys
import time
import urllib3
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple
from xml.sax.saxutils import escape as xml_escape

import feedparser
import requests
from opencc import OpenCC

urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)

# =============================================================================
# Configuration
# =============================================================================

TZ_TW = dt.timezone(dt.timedelta(hours=8))
BASE_URL = os.environ.get("PAGES_BASE_URL", "https://cxcross5320.github.io/feeder-rss").rstrip("/")
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
GEMINI_ENDPOINT = "https://generativelanguage.googleapis.com/v1beta/openai/chat/completions"
GEMINI_MODELS = ["models/gemini-flash-latest", "gemini-2.5-flash"]

PUBLIC_DIR = Path("public")
FEEDS_DIR = PUBLIC_DIR / "feeds"
STATE_DIR = PUBLIC_DIR / "state"
CACHE_DIR = Path("cache")

MAX_ITEMS_PER_MIRROR = 25
TRANSLATION_BATCH_SIZE = 45
MAX_DIGEST_ARCHIVE = 40
TRANSLATION_TTL_DAYS = 60
DIGEST_LOOKBACK_HOURS = 15

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) "
        "Chrome/131.0.0.0 Safari/537.36"
    ),
    "Accept": "application/rss+xml, application/atom+xml, application/xml, text/xml;q=0.9, */*;q=0.8",
}

# Same gambling blocklist used in Feeder for GNN / 4Gamers
GAMBLING_BLOCK_RE = re.compile(
    r"(?i)(?:娛樂城|博[弈奕](?:遊戲|手遊|類|平台)|線上博[弈奕]|休閒博[弈奕]|"
    r"老虎機|吃角子|角子機|拉霸機|捕魚機|捕魚達人|捕魚大|捕魚遊戲|水果盤|"
    r"柏青哥|柏青斯洛|小鋼珠|百家樂|骰寶|棋牌(?:遊戲|手遊)|"
    r"包你發|滿貫大亨|老子有錢|金好運|金猴爺|宅神爺|神來也|"
    r"明星[3三]缺[1一]|角子共玩|星城\s*Online|聚寶\s*Online|錢街\s*Online|金爸爸)"
)

INVALID_XML_CHARS_RE = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f]")

# Complete v12 32-feed lineup
# mode:
#   - "translate": mirror XML + Gemini EN/JA -> zh-TW title ("繁中｜原文")
#   - "s2twp":     mirror XML + OpenCC Simplified -> Traditional Taiwan
#   - "digest":    direct zh-TW feed (not mirrored; only read for Daily Digest)
FEEDS: List[Dict[str, Any]] = [
    # 1. 科技與系統避雷
    {"category": "1. 科技與系統避雷", "name": "Ars Technica", "slug": "ars_technica", "lang": "en", "mode": "translate", "url": "https://feeds.arstechnica.com/arstechnica/index"},
    {"category": "1. 科技與系統避雷", "name": "藍點網", "slug": "landian", "lang": "zh-cn", "mode": "s2twp", "url": "https://www.landian.news/feed"},
    {"category": "1. 科技與系統避雷", "name": "TechNews 科技新報 - 半導體", "slug": "technews_semi", "lang": "zh-tw", "mode": "digest", "url": "https://technews.tw/category/component/semiconductor/feed/"},
    {"category": "1. 科技與系統避雷", "name": "TechNews 科技新報 - 能源科技", "slug": "technews_energy", "lang": "zh-tw", "mode": "digest", "url": "https://technews.tw/category/%E8%83%BD%E6%BA%90%E7%A7%91%E6%8A%80/feed/"},
    {"category": "1. 科技與系統避雷", "name": "iThome 資安頻道", "slug": "ithome_security", "lang": "zh-tw", "mode": "digest", "url": "https://www.ithome.com.tw/rss/security"},
    {"category": "1. 科技與系統避雷", "name": "Simon Willison's Weblog", "slug": "simon_willison", "lang": "en", "mode": "translate", "url": "https://simonwillison.net/atom/everything/"},
    {"category": "1. 科技與系統避雷", "name": "PanSci 泛科學", "slug": "pansci", "lang": "zh-tw", "mode": "digest", "url": "https://pansci.asia/feed"},

    # 2. 財經與原物料
    {"category": "2. 財經與原物料", "name": "中央社 - 產經證券", "slug": "cna_finance", "lang": "zh-tw", "mode": "digest", "url": "https://feeds.feedburner.com/rsscna/finance"},
    {"category": "2. 財經與原物料", "name": "MacroMicro 財經M平方", "slug": "macromicro", "lang": "zh-tw", "mode": "digest", "url": "https://www.macromicro.me/feed"},
    {"category": "2. 財經與原物料", "name": "Investing.com - 商品期貨", "slug": "investing_commodities", "lang": "en", "mode": "translate", "url": "https://www.investing.com/rss/news_11.rss"},
    {"category": "2. 財經與原物料", "name": "Oilprice.com", "slug": "oilprice", "lang": "en", "mode": "translate", "url": "https://oilprice.com/rss/main"},

    # 3. 國內外時事與民生
    {"category": "3. 國內外時事與民生", "name": "公視新聞網", "slug": "pts_news", "lang": "zh-tw", "mode": "digest", "url": "https://news.pts.org.tw/xml/newsfeed.xml"},
    {"category": "3. 國內外時事與民生", "name": "中央社 - 生活", "slug": "cna_life", "lang": "zh-tw", "mode": "digest", "url": "https://feeds.feedburner.com/rsscna/lifehealth"},
    {"category": "3. 國內外時事與民生", "name": "中央社 - 政治", "slug": "cna_politics", "lang": "zh-tw", "mode": "digest", "url": "https://feeds.feedburner.com/rsscna/politics"},
    {"category": "3. 國內外時事與民生", "name": "內政部 - 新聞發布", "slug": "moi_news", "lang": "zh-tw", "mode": "digest", "url": "https://www.moi.gov.tw/OpenData.aspx?SN=76F358C679FAD4CF"},
    {"category": "3. 國內外時事與民生", "name": "衛福部食藥署 - 本署新聞", "slug": "fda_news", "lang": "zh-tw", "mode": "digest", "url": "https://www.fda.gov.tw/TC/rssNews.ashx"},
    {"category": "3. 國內外時事與民生", "name": "BBC News - World", "slug": "bbc_world", "lang": "en", "mode": "translate", "url": "https://feeds.bbci.co.uk/news/world/rss.xml"},
    {"category": "3. 國內外時事與民生", "name": "CNA 亞洲新聞台 - Asia", "slug": "cna_asia", "lang": "en", "mode": "translate", "url": "https://www.channelnewsasia.com/api/v1/rss-outbound-feed?_format=xml&category=6511"},
    {"category": "3. 國內外時事與民生", "name": "nippon.com 日本網", "slug": "nippon_hk", "lang": "zh-tw", "mode": "digest", "url": "https://www.nippon.com/list/feed/rss_hk"},

    # 4. 動畫與遊戲
    {"category": "4. 動畫與遊戲", "name": "4Gamers", "slug": "4gamers", "lang": "zh-tw", "mode": "digest", "filter_gambling": True, "url": "https://www.4gamers.com.tw/rss/latest-news"},
    {"category": "4. 動畫與遊戲", "name": "QooApp 新聞", "slug": "qooapp", "lang": "zh-tw", "mode": "digest", "url": "https://news.qoo-app.com/feed"},
    {"category": "4. 動畫與遊戲", "name": "AUTOMATON WEST", "slug": "automaton_west", "lang": "en", "mode": "translate", "url": "https://automaton-media.com/en/feed/"},
    {"category": "4. 動畫與遊戲", "name": "Fuwanovel", "slug": "fuwanovel", "lang": "en", "mode": "translate", "url": "https://fuwanovel.moe/feed/"},
    {"category": "4. 動畫與遊戲", "name": "BugBug.NEWS", "slug": "bugbug_news", "lang": "ja", "mode": "translate", "url": "https://www.bugbug.news/feed/"},
    {"category": "4. 動畫與遊戲", "name": "Noisy Pixel", "slug": "noisy_pixel", "lang": "en", "mode": "translate", "url": "https://noisypixel.net/feed/"},
    {"category": "4. 動畫與遊戲", "name": "日刊電電", "slug": "denden", "lang": "zh-tw", "mode": "digest", "url": "https://www.toy-people.com/rss_denden.php"},
    {"category": "4. 動畫與遊戲", "name": "巴哈姆特 GNN 新聞網", "slug": "gnn", "lang": "zh-tw", "mode": "digest", "filter_gambling": True, "url": "https://gnn.gamer.com.tw/rss_utf8.xml"},

    # 5. 真人影劇與電影
    {"category": "5. 真人影劇與電影", "name": "電影神搜", "slug": "agentm", "lang": "zh-tw", "mode": "digest", "url": "https://news.agentm.tw/feed/"},
    {"category": "5. 真人影劇與電影", "name": "SCREEN FANDOM", "slug": "screen_fandom", "lang": "zh-tw", "mode": "digest", "url": "https://rss.toy-people.com/rss_screen_fandom"},

    # 6. 小眾新硬體
    {"category": "6. 小眾新硬體", "name": "Liliputing", "slug": "liliputing", "lang": "en", "mode": "translate", "url": "https://liliputing.com/feed/"},
    {"category": "6. 小眾新硬體", "name": "CNX Software", "slug": "cnx_software", "lang": "en", "mode": "translate", "url": "https://www.cnx-software.com/feed/"},
    {"category": "6. 小眾新硬體", "name": "Hackaday", "slug": "hackaday", "lang": "en", "mode": "translate", "url": "https://hackaday.com/blog/feed/"},
]

CC_S2TWP = OpenCC("s2twp")


# =============================================================================
# Helpers
# =============================================================================

def clean_xml_text(text: str) -> str:
    if not text:
        return ""
    return INVALID_XML_CHARS_RE.sub("", text)


def wrap_cdata(text: str) -> str:
    safe = clean_xml_text(text).replace("]]>", "]]]]><![CDATA[>")
    return f"<![CDATA[{safe}]]>"


def convert_html_s2twp(raw_html: str) -> str:
    """Convert Simplified Chinese text to Taiwan Traditional Chinese without breaking HTML tags or URLs."""
    if not raw_html:
        return ""
    parts = re.split(r"(<[^>]+>)", raw_html)
    out = []
    for part in parts:
        if part.startswith("<") and part.endswith(">"):
            out.append(part)
        else:
            out.append(CC_S2TWP.convert(part))
    return "".join(out)


def strip_html(raw_html: str) -> str:
    if not raw_html:
        return ""
    no_tags = re.sub(r"<[^>]+>", " ", raw_html)
    return re.sub(r"\s+", " ", html.unescape(no_tags)).strip()


def title_key(lang: str, title: str) -> str:
    return hashlib.sha256(f"{lang}::{title.strip()}".encode("utf-8")).hexdigest()[:24]


def parse_entry_dt(entry: Any) -> Optional[dt.datetime]:
    for attr in ("published_parsed", "updated_parsed", "created_parsed"):
        st = getattr(entry, attr, None) or entry.get(attr)
        if st:
            try:
                ts = calendar.timegm(st)
                return dt.datetime.fromtimestamp(ts, tz=dt.timezone.utc)
            except Exception:
                pass
    return None


def format_rfc2822(d: Optional[dt.datetime]) -> str:
    if d is None:
        d = dt.datetime.now(dt.timezone.utc)
    if d.tzinfo is None:
        d = d.replace(tzinfo=dt.timezone.utc)
    return email.utils.format_datetime(d)


def load_json_state(filename: str, default: Any) -> Any:
    local_path = CACHE_DIR / filename
    if local_path.exists():
        try:
            return json.loads(local_path.read_text(encoding="utf-8"))
        except Exception as exc:
            print(f"[WARN] Failed reading local cache {local_path}: {exc}")

    # Fallback: restore from previously deployed GitHub Pages state
    remote_url = f"{BASE_URL}/state/{filename}"
    try:
        r = requests.get(remote_url, headers=HEADERS, timeout=15)
        if r.status_code == 200:
            data = r.json()
            print(f"[INFO] Restored {filename} from live GitHub Pages state.")
            return data
    except Exception:
        pass
    return default


def save_json_state(filename: str, data: Any) -> None:
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    STATE_DIR.mkdir(parents=True, exist_ok=True)
    payload = json.dumps(data, ensure_ascii=False, indent=2)
    (CACHE_DIR / filename).write_text(payload, encoding="utf-8")
    (STATE_DIR / filename).write_text(payload, encoding="utf-8")


def fetch_remote_fallback_xml(slug: str) -> Optional[str]:
    remote_url = f"{BASE_URL}/feeds/{slug}.xml"
    try:
        r = requests.get(remote_url, headers=HEADERS, timeout=15)
        if r.status_code == 200 and "<rss" in r.text:
            return r.text
    except Exception:
        pass
    return None


def fetch_feed(url: str) -> Optional[feedparser.FeedParserDict]:
    try:
        resp = requests.get(url, headers=HEADERS, timeout=25)
        resp.raise_for_status()
        content = resp.content
    except requests.exceptions.SSLError:
        try:
            resp = requests.get(url, headers=HEADERS, timeout=25, verify=False)
            resp.raise_for_status()
            content = resp.content
        except Exception as exc:
            print(f"[WARN] Fetch failed (SSL fallback) {url}: {exc}")
            return None
    except Exception as exc:
        print(f"[WARN] Fetch failed {url}: {exc}")
        return None

    parsed = feedparser.parse(content)
    if not parsed.entries:
        print(f"[WARN] Parsed 0 entries from {url}")
        return None
    return parsed


# =============================================================================
# Gemini OpenAI-Compatible Client
# =============================================================================

def call_gemini(
    system_prompt: str,
    user_prompt: str,
    temperature: float = 0.2,
    max_tokens: int = 8192,
) -> Optional[str]:
    if not GEMINI_API_KEY:
        print("[ERROR] GEMINI_API_KEY is missing!")
        return None

    headers = {
        "Authorization": f"Bearer {GEMINI_API_KEY}",
        "Content-Type": "application/json",
    }

    for model in GEMINI_MODELS:
        payload = {
            "model": model,
            "messages": [
                {"role": "system", "content": system_prompt},
                {"role": "user", "content": user_prompt},
            ],
            "temperature": temperature,
            "max_tokens": max_tokens,
        }
        for attempt in range(3):
            try:
                resp = requests.post(
                    GEMINI_ENDPOINT,
                    headers=headers,
                    json=payload,
                    timeout=90,
                )
                if resp.status_code == 200:
                    data = resp.json()
                    content = data["choices"][0]["message"]["content"]
                    if content:
                        return content.strip()
                elif resp.status_code == 429:
                    wait = 15 * (attempt + 1)
                    print(f"[WARN] Gemini {model} rate-limited (429), retrying in {wait}s...")
                    time.sleep(wait)
                    continue
                elif resp.status_code in (500, 502, 503, 504):
                    wait = 5 * (attempt + 1)
                    print(f"[WARN] Gemini {model} HTTP {resp.status_code}, retrying in {wait}s...")
                    time.sleep(wait)
                    continue
                elif resp.status_code in (400, 404):
                    print(f"[WARN] Gemini {model} HTTP {resp.status_code}: {resp.text[:200]}")
                    break  # try fallback model
                else:
                    print(f"[ERROR] Gemini {model} HTTP {resp.status_code}: {resp.text[:200]}")
                    return None
            except Exception as exc:
                wait = 4 * (attempt + 1)
                print(f"[WARN] Gemini request error ({exc}), retrying in {wait}s...")
                time.sleep(wait)
    return None


def extract_json_object(raw_text: str) -> Optional[Dict[str, Any]]:
    if not raw_text:
        return None
    cleaned = re.sub(r"^```(?:json)?\s*|\s*```$", "", raw_text.strip(), flags=re.IGNORECASE)
    try:
        obj = json.loads(cleaned)
        if isinstance(obj, dict):
            return obj
    except Exception:
        pass
    match = re.search(r"\{[\s\S]*\}", cleaned)
    if match:
        try:
            obj = json.loads(match.group(0))
            if isinstance(obj, dict):
                return obj
        except Exception:
            pass
    return None


def translate_titles_batch(
    pending: List[Tuple[str, str, str]],
    cache: Dict[str, Dict[str, Any]],
) -> None:
    """
    pending: list of (cache_key, lang, orig_title)
    Translates in batches and updates `cache` in-place.
    """
    if not pending:
        return

    now_iso = dt.datetime.now(dt.timezone.utc).isoformat()
    sys_prompt = (
        "你是專業的台灣繁體中文新聞標題編譯。請將輸入的英文或日文新聞標題精準翻譯為自然流暢的台灣繁體中文。\n"
        "規則：\n"
        "1. 務必使用台灣慣用詞彙（例如：晶片、軟體、伺服器、記憶體、手遊、動畫、網路、影片），禁用中國大陸用語。\n"
        "2. 客觀直譯，忠實傳達原意，禁止誇張、情緒化或農場式標題。\n"
        "3. 品牌名、晶片型號、開源專案名、作品專有名詞可保留原文或採用台灣通譯。\n"
        "4. 僅回傳合法的 JSON 物件，鍵為輸入編號字串（如 \"0\", \"1\"），值為翻譯後的繁體中文標題，不要附加任何說明文字。"
    )

    for i in range(0, len(pending), TRANSLATION_BATCH_SIZE):
        chunk = pending[i : i + TRANSLATION_BATCH_SIZE]
        req_obj = {str(idx): orig_title for idx, (_, _, orig_title) in enumerate(chunk)}
        user_prompt = json.dumps(req_obj, ensure_ascii=False)
        raw = call_gemini(sys_prompt, user_prompt, temperature=0.1, max_tokens=8192)
        parsed = extract_json_object(raw or "")
        if parsed:
            ok_count = 0
            for idx, (k, _, orig_title) in enumerate(chunk):
                zh = parsed.get(str(idx))
                if isinstance(zh, str) and zh.strip():
                    cache[k] = {
                        "zh": zh.strip(),
                        "orig": orig_title,
                        "ts": now_iso,
                    }
                    ok_count += 1
            print(f"[INFO] Translation batch {i // TRANSLATION_BATCH_SIZE + 1}: {ok_count}/{len(chunk)} ok.")
        else:
            print(f"[WARN] Translation batch {i // TRANSLATION_BATCH_SIZE + 1} failed to parse JSON.")
        if i + TRANSLATION_BATCH_SIZE < len(pending):
            time.sleep(4)


def prune_translation_cache(cache: Dict[str, Dict[str, Any]]) -> Dict[str, Dict[str, Any]]:
    cutoff = dt.datetime.now(dt.timezone.utc) - dt.timedelta(days=TRANSLATION_TTL_DAYS)
    kept: Dict[str, Dict[str, Any]] = {}
    for k, v in cache.items():
        try:
            ts = dt.datetime.fromisoformat(v.get("ts", ""))
            if ts.tzinfo is None:
                ts = ts.replace(tzinfo=dt.timezone.utc)
            if ts >= cutoff:
                kept[k] = v
        except Exception:
            kept[k] = v
    return kept


# =============================================================================
# RSS 2.0 XML Serializer (Preserves Content, Links, GUIDs & Thumbnails)
# =============================================================================

def build_mirror_rss_xml(
    feed_cfg: Dict[str, Any],
    parsed: feedparser.FeedParserDict,
    title_map: Dict[str, str],
) -> str:
    channel_title = feed_cfg["name"]
    channel_link = parsed.feed.get("link") or feed_cfg["url"]
    channel_desc = parsed.feed.get("subtitle") or parsed.feed.get("description") or channel_title
    self_url = f"{BASE_URL}/feeds/{feed_cfg['slug']}.xml"
    is_s2twp = feed_cfg["mode"] == "s2twp"

    if is_s2twp:
        channel_desc = CC_S2TWP.convert(channel_desc)

    lines = [
        '<?xml version="1.0" encoding="UTF-8"?>',
        '<rss version="2.0" '
        'xmlns:content="http://purl.org/rss/1.0/modules/content/" '
        'xmlns:dc="http://purl.org/dc/elements/1.1/" '
        'xmlns:media="http://search.yahoo.com/mrss/" '
        'xmlns:atom="http://www.w3.org/2005/Atom">',
        "  <channel>",
        f"    <title>{xml_escape(clean_xml_text(channel_title))}</title>",
        f"    <link>{xml_escape(clean_xml_text(channel_link))}</link>",
        f'    <atom:link href="{xml_escape(self_url)}" rel="self" type="application/rss+xml" />',
        f"    <description>{xml_escape(clean_xml_text(channel_desc))}</description>",
        f"    <lastBuildDate>{format_rfc2822(dt.datetime.now(dt.timezone.utc))}</lastBuildDate>",
    ]

    feed_img = parsed.feed.get("image")
    if isinstance(feed_img, dict) and feed_img.get("href"):
        lines.extend([
            "    <image>",
            f"      <url>{xml_escape(clean_xml_text(feed_img['href']))}</url>",
            f"      <title>{xml_escape(clean_xml_text(channel_title))}</title>",
            f"      <link>{xml_escape(clean_xml_text(channel_link))}</link>",
            "    </image>",
        ])

    for entry in parsed.entries[:MAX_ITEMS_PER_MIRROR]:
        orig_title = html.unescape((entry.get("title") or "").strip())
        if not orig_title:
            continue
        link = (entry.get("link") or "").strip()
        guid = (entry.get("id") or link or orig_title).strip()
        pub_dt = parse_entry_dt(entry)
        author = (entry.get("author") or "").strip()

        if is_s2twp:
            final_title = CC_S2TWP.convert(orig_title)
        else:
            zh = title_map.get(orig_title)
            final_title = f"{zh}｜{orig_title}" if zh else orig_title

        summary_html = entry.get("summary") or entry.get("description") or ""
        content_html = ""
        if entry.get("content") and isinstance(entry.content, list):
            content_html = entry.content[0].get("value") or ""

        if is_s2twp:
            summary_html = convert_html_s2twp(summary_html)
            content_html = convert_html_s2twp(content_html)
            if author:
                author = CC_S2TWP.convert(author)

        lines.append("    <item>")
        lines.append(f"      <title>{xml_escape(clean_xml_text(final_title))}</title>")
        if link:
            lines.append(f"      <link>{xml_escape(clean_xml_text(link))}</link>")
        lines.append(f'      <guid isPermaLink="false">{xml_escape(clean_xml_text(guid))}</guid>')
        lines.append(f"      <pubDate>{format_rfc2822(pub_dt)}</pubDate>")
        if author:
            lines.append(f"      <dc:creator>{xml_escape(clean_xml_text(author))}</dc:creator>")

        if summary_html:
            lines.append(f"      <description>{wrap_cdata(summary_html)}</description>")
        if content_html:
            lines.append(f"      <content:encoded>{wrap_cdata(content_html)}</content:encoded>")

        # Preserve thumbnails / enclosures for Feeder list view
        added_media = set()
        for thumb in entry.get("media_thumbnail") or []:
            u = thumb.get("url")
            if u and u not in added_media:
                lines.append(f'      <media:thumbnail url="{xml_escape(clean_xml_text(u))}" />')
                added_media.add(u)

        for mc in entry.get("media_content") or []:
            u = mc.get("url")
            if u and u not in added_media:
                mtype = mc.get("type") or ""
                type_attr = f' type="{xml_escape(clean_xml_text(mtype))}"' if mtype else ""
                lines.append(f'      <media:content url="{xml_escape(clean_xml_text(u))}"{type_attr} />')
                added_media.add(u)

        for enc in entry.get("enclosures") or []:
            u = enc.get("href") or enc.get("url")
            if u and u not in added_media:
                etype = enc.get("type") or "image/jpeg"
                elen = enc.get("length") or "0"
                lines.append(
                    f'      <enclosure url="{xml_escape(clean_xml_text(u))}" '
                    f'length="{xml_escape(str(elen))}" type="{xml_escape(clean_xml_text(etype))}" />'
                )
                added_media.add(u)

        lines.append("    </item>")

    lines.extend(["  </channel>", "</rss>", ""])
    return "\n".join(lines)


# =============================================================================
# Twice-Daily AI Digest Generator (06:40 & 20:40 CST)
# =============================================================================

def decide_digest_slot(now_tw: dt.datetime, existing_ids: set) -> Optional[Tuple[str, str]]:
    """
    Returns (digest_id, slot_label) if a digest should be generated now, else None.
    Supports FORCE_DIGEST=true for manual testing via workflow_dispatch.
    """
    force = os.environ.get("FORCE_DIGEST", "false").lower() == "true"
    date_str = now_tw.strftime("%Y-%m-%d")

    if force:
        stamp = now_tw.strftime("%Y-%m-%d-%H%M")
        return (f"digest-manual-{stamp}", f"{date_str} 測試總報（{now_tw.strftime('%H:%M')}）")

    # Morning window: 06:30 ~ 09:20 CST (resilient to GitHub Actions cron delay)
    if (now_tw.hour == 6 and now_tw.minute >= 30) or now_tw.hour in (7, 8) or (now_tw.hour == 9 and now_tw.minute <= 20):
        did = f"digest-{date_str}-morning"
        if did not in existing_ids:
            return (did, f"{date_str} 早報｜隔夜歐美與全球重點")

    # Evening window: 20:30 ~ 23:20 CST
    if (now_tw.hour == 20 and now_tw.minute >= 30) or now_tw.hour in (21, 22) or (now_tw.hour == 23 and now_tw.minute <= 20):
        did = f"digest-{date_str}-evening"
        if did not in existing_ids:
            return (did, f"{date_str} 晚報｜今日台灣與亞太重點")

    return None


def generate_digest_html(
    slot_label: str,
    recent_by_cat: Dict[str, List[Dict[str, str]]],
) -> Optional[str]:
    total_articles = sum(len(v) for v in recent_by_cat.values())
    if total_articles == 0:
        print("[WARN] No recent articles available for digest.")
        return None

    sections_text = []
    for cat, items in recent_by_cat.items():
        if not items:
            continue
        lines = [f"### {cat}"]
        for item in items[:25]:
            snippet = f" — {item['snippet']}" if item.get("snippet") else ""
            lines.append(f"- [{item['source']}] {item['title']} | URL: {item['link']}{snippet}")
        sections_text.append("\n".join(lines))

    system_prompt = (
        "你是專業、客觀、精練的繁體中文（台灣用語）情報分析幕僚。\n"
        "請根據提供的新聞素材，為讀者撰寫一份結構清晰、無政治口水、無農場標題黨的重點總報。\n"
        "輸出格式嚴格要求：\n"
        "1. 直接輸出乾淨的 HTML 片段（只使用 <h2>、<ul>、<li>、<strong>、<p>、<a> 標籤），不要包含 <html>、<body> 或 Markdown 語法（如 ```html 或 **）。\n"
        "2. 依照這 6 個分類順序撰寫 <h2> 區塊：1. 科技與系統避雷、2. 財經與原物料、3. 國內外時事與民生、4. 動畫與遊戲、5. 真人影劇與電影、6. 小眾新硬體。\n"
        "3. 每個分類挑選 3～6 則最具實質資訊量的重點（若該分類本時段新聞稀少，列出 1～2 則或簡述「本時段無重大更新」即可）。\n"
        "4. 每一條 <li> 格式：<strong>精練標題</strong>：1～2 句直述事實與影響（含具體數據、型號、政策細節或避雷重點），並在句尾附上原始連結 <a href=\"實際URL\">來源名稱</a>。\n"
        "5. 嚴格確保所有 <a> 連結都直接取自提供素材中的真實 URL，絕不可編造網址或新聞細節。\n"
        "6. 相同事件若有多家媒體報導，請整併成同一條重點，避免重複。\n"
        "7. 最後用一段 2～3 句的 <p> 簡述本時段跨領域最值得留意的 1～2 條脈絡，不要加「總結：」或制式寒暄。"
    )

    user_prompt = (
        f"總報期別：{slot_label}\n"
        f"以下是過去 {DIGEST_LOOKBACK_HOURS} 小時內蒐集到的各分類新聞素材：\n\n"
        + "\n\n".join(sections_text)
    )

    raw = call_gemini(system_prompt, user_prompt, temperature=0.25, max_tokens=6000)
    if not raw:
        return None
    cleaned = re.sub(r"^```(?:html)?\s*|\s*```$", "", raw.strip(), flags=re.IGNORECASE)
    return cleaned


def build_digest_rss_xml(digests: List[Dict[str, Any]]) -> str:
    self_url = f"{BASE_URL}/feeds/daily_digest.xml"
    lines = [
        '<?xml version="1.0" encoding="UTF-8"?>',
        '<rss version="2.0" '
        'xmlns:content="http://purl.org/rss/1.0/modules/content/" '
        'xmlns:atom="http://www.w3.org/2005/Atom">',
        "  <channel>",
        "    <title>AI 每日重點總報（早晚雙報）</title>",
        f"    <link>{xml_escape(BASE_URL + '/')}</link>",
        f'    <atom:link href="{xml_escape(self_url)}" rel="self" type="application/rss+xml" />',
        "    <description>每日 06:40 與 20:40（台灣時間）自動彙整 32 條精選來源的跨分類事實總報。</description>",
        f"    <lastBuildDate>{format_rfc2822(dt.datetime.now(dt.timezone.utc))}</lastBuildDate>",
    ]

    for d in digests[:MAX_DIGEST_ARCHIVE]:
        lines.extend([
            "    <item>",
            f"      <title>{xml_escape(clean_xml_text(d['title']))}</title>",
            f"      <link>{xml_escape(BASE_URL + '/#' + d['id'])}</link>",
            f'      <guid isPermaLink="false">{xml_escape(clean_xml_text(d["id"]))}</guid>',
            f"      <pubDate>{xml_escape(d['pubDate'])}</pubDate>",
            f"      <description>{wrap_cdata(d['html'])}</description>",
            f"      <content:encoded>{wrap_cdata(d['html'])}</content:encoded>",
            "    </item>",
        ])

    lines.extend(["  </channel>", "</rss>", ""])
    return "\n".join(lines)


# =============================================================================
# Status Dashboard HTML
# =============================================================================

def build_index_html(
    now_tw: dt.datetime,
    mirror_status: List[Dict[str, Any]],
    digests: List[Dict[str, Any]],
) -> str:
    rows = []
    for st in mirror_status:
        badge = "OK" if st["ok"] else "FALLBACK"
        color = "#4ade80" if st["ok"] else "#facc15"
        rows.append(
            f"<tr>"
            f"<td>{html.escape(st['category'])}</td>"
            f"<td>{html.escape(st['name'])}</td>"
            f"<td>{html.escape(st['mode'])}</td>"
            f"<td style='color:{color};font-weight:600'>{badge} ({st['count']})</td>"
            f"<td><a href='feeds/{st['slug']}.xml'>feeds/{st['slug']}.xml</a></td>"
            f"</tr>"
        )

    latest_digest_title = html.escape(digests[0]["title"]) if digests else "尚未產出"
    return f"""<!DOCTYPE html>
<html lang="zh-Hant">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  <title>Feeder RSS 自動化中繼站</title>
  <style>
    body {{ font-family: system-ui, -apple-system, sans-serif; background: #0f172a; color: #e2e8f0; max-width: 960px; margin: 2rem auto; padding: 0 1rem; line-height: 1.6; }}
    h1, h2 {{ color: #f8fafc; }}
    a {{ color: #38bdf8; text-decoration: none; }}
    a:hover {{ text-decoration: underline; }}
    .card {{ background: #1e293b; border-radius: 10px; padding: 1rem 1.25rem; margin-bottom: 1.5rem; }}
    table {{ width: 100%; border-collapse: collapse; font-size: 0.92rem; }}
    th, td {{ text-align: left; padding: 0.6rem 0.5rem; border-bottom: 1px solid #334155; }}
    th {{ color: #94a3b8; }}
  </style>
</head>
<body>
  <h1>Feeder RSS 自動化中繼站</h1>
  <div class="card">
    <div><strong>最後更新（台灣時間）：</strong>{now_tw.strftime('%Y-%m-%d %H:%M:%S')}</div>
    <div><strong>每日重點總報：</strong><a href="feeds/daily_digest.xml">feeds/daily_digest.xml</a>（共保留 {len(digests)} 期，最新：{latest_digest_title}）</div>
  </div>
  <h2>鏡像翻譯來源（14 條）</h2>
  <div class="card">
    <table>
      <thead><tr><th>分類</th><th>來源</th><th>模式</th><th>狀態</th><th>RSS 網址</th></tr></thead>
      <tbody>{''.join(rows)}</tbody>
    </table>
  </div>
</body>
</html>
"""


# =============================================================================
# Main Orchestrator
# =============================================================================

def main() -> int:
    now_utc = dt.datetime.now(dt.timezone.utc)
    now_tw = now_utc.astimezone(TZ_TW)
    print(f"[INFO] Starting RSS pipeline at {now_tw.strftime('%Y-%m-%d %H:%M:%S CST')}")

    FEEDS_DIR.mkdir(parents=True, exist_ok=True)
    STATE_DIR.mkdir(parents=True, exist_ok=True)
    CACHE_DIR.mkdir(parents=True, exist_ok=True)

    trans_cache: Dict[str, Dict[str, Any]] = load_json_state("translations.json", {})
    digests: List[Dict[str, Any]] = load_json_state("digests.json", [])
    existing_digest_ids = {d["id"] for d in digests if isinstance(d, dict) and "id" in d}

    digest_slot = decide_digest_slot(now_tw, existing_digest_ids)
    need_digest = digest_slot is not None
    print(f"[INFO] Digest run needed: {need_digest} ({digest_slot})")

    # 1. Fetch needed feeds
    parsed_feeds: Dict[str, feedparser.FeedParserDict] = {}
    for cfg in FEEDS:
        # On non-digest runs, skip pure zh-TW digest-only feeds to keep runs fast
        if cfg["mode"] == "digest" and not need_digest:
            continue
        parsed = fetch_feed(cfg["url"])
        if parsed:
            parsed_feeds[cfg["slug"]] = parsed

    # 2. Collect untranslated EN/JA titles across all mirrored feeds
    pending_trans: List[Tuple[str, str, str]] = []
    seen_keys = set()
    for cfg in FEEDS:
        if cfg["mode"] != "translate":
            continue
        parsed = parsed_feeds.get(cfg["slug"])
        if not parsed:
            continue
        for entry in parsed.entries[:MAX_ITEMS_PER_MIRROR]:
            orig_title = html.unescape((entry.get("title") or "").strip())
            if not orig_title:
                continue
            k = title_key(cfg["lang"], orig_title)
            if k not in trans_cache and k not in seen_keys:
                pending_trans.append((k, cfg["lang"], orig_title))
                seen_keys.add(k)

    print(f"[INFO] New foreign titles to translate: {len(pending_trans)}")
    if pending_trans:
        translate_titles_batch(pending_trans, trans_cache)

    # 3. Write 14 mirrored XML files
    mirror_status: List[Dict[str, Any]] = []
    for cfg in FEEDS:
        if cfg["mode"] not in ("translate", "s2twp"):
            continue
        slug = cfg["slug"]
        out_path = FEEDS_DIR / f"{slug}.xml"
        parsed = parsed_feeds.get(slug)

        if parsed:
            tmap: Dict[str, str] = {}
            if cfg["mode"] == "translate":
                for entry in parsed.entries[:MAX_ITEMS_PER_MIRROR]:
                    orig = html.unescape((entry.get("title") or "").strip())
                    k = title_key(cfg["lang"], orig)
                    if k in trans_cache and trans_cache[k].get("zh"):
                        tmap[orig] = trans_cache[k]["zh"]

            xml_text = build_mirror_rss_xml(cfg, parsed, tmap)
            out_path.write_text(xml_text, encoding="utf-8")
            mirror_status.append({
                "category": cfg["category"],
                "name": cfg["name"],
                "slug": slug,
                "mode": cfg["mode"],
                "ok": True,
                "count": min(len(parsed.entries), MAX_ITEMS_PER_MIRROR),
            })
        else:
            fallback_xml = fetch_remote_fallback_xml(slug)
            if fallback_xml:
                out_path.write_text(fallback_xml, encoding="utf-8")
            mirror_status.append({
                "category": cfg["category"],
                "name": cfg["name"],
                "slug": slug,
                "mode": cfg["mode"],
                "ok": False,
                "count": 0,
            })

    # 4. Generate Twice-Daily AI Digest if due
    if need_digest and digest_slot:
        digest_id, slot_label = digest_slot
        cutoff_utc = now_utc - dt.timedelta(hours=DIGEST_LOOKBACK_HOURS)
        recent_by_cat: Dict[str, List[Dict[str, str]]] = {}

        for cfg in FEEDS:
            cat = cfg["category"]
            recent_by_cat.setdefault(cat, [])
            parsed = parsed_feeds.get(cfg["slug"])
            if not parsed:
                continue

            for entry in parsed.entries[:25]:
                orig_title = html.unescape((entry.get("title") or "").strip())
                link = (entry.get("link") or "").strip()
                if not orig_title or not link:
                    continue
                if cfg.get("filter_gambling") and GAMBLING_BLOCK_RE.search(orig_title):
                    continue

                pub_dt = parse_entry_dt(entry)
                if pub_dt and pub_dt < cutoff_utc:
                    continue

                display_title = orig_title
                if cfg["mode"] == "s2twp":
                    display_title = CC_S2TWP.convert(orig_title)
                elif cfg["mode"] == "translate":
                    k = title_key(cfg["lang"], orig_title)
                    if k in trans_cache and trans_cache[k].get("zh"):
                        display_title = f"{trans_cache[k]['zh']} ({orig_title})"

                snippet = strip_html(entry.get("summary") or "")[:140]
                if cfg["mode"] == "s2twp" and snippet:
                    snippet = CC_S2TWP.convert(snippet)

                recent_by_cat[cat].append({
                    "source": cfg["name"],
                    "title": display_title,
                    "link": link,
                    "snippet": snippet,
                })

        digest_html = generate_digest_html(slot_label, recent_by_cat)
        if digest_html:
            digests.insert(0, {
                "id": digest_id,
                "title": slot_label,
                "pubDate": format_rfc2822(now_tw),
                "html": digest_html,
            })
            digests = digests[:MAX_DIGEST_ARCHIVE]
            print(f"[INFO] Generated digest: {slot_label}")
        else:
            print("[WARN] Digest generation returned empty result.")

    # Always write daily_digest.xml and status dashboard
    (FEEDS_DIR / "daily_digest.xml").write_text(build_digest_rss_xml(digests), encoding="utf-8")
    (PUBLIC_DIR / "index.html").write_text(build_index_html(now_tw, mirror_status, digests), encoding="utf-8")
    # Ensure Jekyll does not interfere with static files
    (PUBLIC_DIR / ".nojekyll").write_text("", encoding="utf-8")

    # Persist pruned cache & state
    trans_cache = prune_translation_cache(trans_cache)
    save_json_state("translations.json", trans_cache)
    save_json_state("digests.json", digests)

    print(f"[INFO] Done. Translation cache entries: {len(trans_cache)}, Digests archived: {len(digests)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
