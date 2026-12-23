#!/usr/bin/env python3
"""
Feeder RSS Automation Pipeline (v5.5 - Landian Ad-Banner Filter + Full-Text s2twp + 30-Feed Build)
- Mirrors 12 EN/JA feeds with Traditional Chinese (Taiwan) title translation via Gemini API
- Mirrors 1 ZH-CN feed (藍點網) with full-article extraction, ad-banner stripping, and OpenCC (s2twp) conversion (zero AI quota used)
- Tier-2 fallback: curl_cffi (Chrome/Safari TLS fingerprint + HTTP/2)
- Tier-3 fallback: Headless Playwright Chromium for AWS WAF JS challenges (QooApp HTTP 202)
- Local cache + remote fallback XML retention to prevent empty feeds during transient source outages
- Generates a twice-daily (06:40 & 20:40 CST) cross-category AI Digest RSS across 30 sources
- Supports CLEAR_DIGESTS=true via manual workflow_dispatch to reset archived digests without wiping translation cache
- Publishes static XML feeds and a status dashboard to ./public for GitHub Pages
"""

import calendar
import collections
import concurrent.futures
import datetime as dt
import email.utils
import hashlib
import html
import json
import os
import re
import shutil
import sys
import time
import urllib.parse
import urllib3
from html.parser import HTMLParser
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple
from xml.sax.saxutils import escape as xml_escape

import feedparser
import requests
from opencc import OpenCC

try:
    from curl_cffi import requests as curl_requests
except ImportError:
    curl_requests = None

try:
    from playwright.sync_api import sync_playwright
except ImportError:
    sync_playwright = None

# Force line-buffered real-time logs in GitHub Actions
try:
    sys.stdout.reconfigure(line_buffering=True)
    sys.stderr.reconfigure(line_buffering=True)
except Exception:
    pass

urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)

# =============================================================================
# Configuration
# =============================================================================

START_MONO = time.monotonic()
TIME_BUDGET_SECONDS = 320  # Hard safety budget (~5m20s) before saving & deploying

TZ_TW = dt.timezone(dt.timedelta(hours=8))
BASE_URL = os.environ.get("PAGES_BASE_URL", "https://cxcross5320.github.io/feeder-rss").rstrip("/")
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
GEMINI_ENDPOINT = "https://generativelanguage.googleapis.com/v1beta/openai/chat/completions"

# Primary: fast, high-quota Flash-Lite; Fallback: Flash Latest
GEMINI_MODELS = ["models/gemini-3.5-flash-lite", "models/gemini-flash-latest"]

PUBLIC_DIR = Path("public")
FEEDS_DIR = PUBLIC_DIR / "feeds"
STATE_DIR = PUBLIC_DIR / "state"
CACHE_DIR = Path("cache")
CACHE_FEEDS_DIR = CACHE_DIR / "feeds"

FETCH_WORKERS = 8
FETCH_CONNECT_TIMEOUT = 6
FETCH_READ_TIMEOUT = 12
FETCH_HARD_DEADLINE = 18  # Wall-clock cap per normal feed
GOV_CONNECT_TIMEOUT = 10
GOV_READ_TIMEOUT = 28
GOV_HARD_DEADLINE = 35    # Extended cap for slow Taiwan .gov.tw endpoints
FETCH_MAX_BYTES = 5 * 1024 * 1024  # 5 MB safety cap

MAX_ITEMS_PER_MIRROR = 25
TRANSLATION_BATCH_SIZE = 35
TRANSLATION_BATCH_SLEEP = 6
MAX_DIGEST_ARCHIVE = 40
TRANSLATION_TTL_DAYS = 60
FULLTEXT_TTL_DAYS = 21
FULLTEXT_MAX_CACHE = 80
FULLTEXT_SCHEMA_VERSION = 2  # Bump to auto-refresh cached fulltext with ad-banner stripping
DIGEST_LOOKBACK_HOURS = 15
DIGEST_MAX_PER_CATEGORY = 28
DIGEST_MAX_UNDATED_PER_SOURCE = 5

USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) "
    "Chrome/131.0.0.0 Safari/537.36"
)

HEADERS = {
    "User-Agent": USER_AGENT,
    "Accept": "application/rss+xml, application/atom+xml, application/xml, text/xml;q=0.9, */*;q=0.8",
    "Accept-Language": "zh-TW,zh;q=0.9,en-US;q=0.8,en;q=0.7",
}

HTML_HEADERS = {
    "User-Agent": USER_AGENT,
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
    "Accept-Language": "zh-TW,zh;q=0.9,en-US;q=0.8,en;q=0.7",
}

GAMBLING_BLOCK_RE = re.compile(
    r"(?i)(?:娛樂城|博[弈奕](?:遊戲|手遊|類|平台)|線上博[弈奕]|休閒博[弈奕]|"
    r"老虎機|吃角子|角子機|拉霸機|捕魚機|捕魚達人|捕魚大|捕魚遊戲|水果盤|"
    r"柏青哥|柏青斯洛|小鋼珠|百家樂|骰寶|棋牌(?:遊戲|手遊)|"
    r"包你發|滿貫大亨|老子有錢|金好運|金猴爺|宅神爺|神來也|"
    r"明星[3三]缺[1一]|角子共玩|星城\s*Online|聚寶\s*Online|錢街\s*Online|金爸爸)"
)

INVALID_XML_CHARS_RE = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f]")

# Final 30-feed lineup (12 EN/JA translate + 1 ZH-CN s2twp + 17 ZH-TW digest)
FEEDS: List[Dict[str, Any]] = [
    # 1. 科技與系統避雷
    {"category": "1. 科技與系統避雷", "name": "Ars Technica", "slug": "ars_technica", "lang": "en", "mode": "translate", "url": "https://feeds.arstechnica.com/arstechnica/index"},
    {"category": "1. 科技與系統避雷", "name": "藍點網", "slug": "landian", "lang": "zh-cn", "mode": "s2twp", "fetch_fulltext": True, "url": "https://www.landian.news/feed"},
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
    {"category": "3. 國內外時事與民生", "name": "BBC News - World", "slug": "bbc_world", "lang": "en", "mode": "translate", "url": "https://feeds.bbci.co.uk/news/world/rss.xml"},
    {"category": "3. 國內外時事與民生", "name": "CNA 亞洲新聞台 - Asia", "slug": "cna_asia", "lang": "en", "mode": "translate", "url": "https://www.channelnewsasia.com/api/v1/rss-outbound-feed?_format=xml&category=6511"},
    {"category": "3. 國內外時事與民生", "name": "nippon.com 日本網", "slug": "nippon_hk", "lang": "zh-tw", "mode": "digest", "url": "https://www.nippon.com/list/feed/rss_hk"},

    # 4. 動畫與遊戲
    {"category": "4. 動畫與遊戲", "name": "4Gamers", "slug": "4gamers", "lang": "zh-tw", "mode": "digest", "filter_gambling": True, "url": "https://www.4gamers.com.tw/rss/latest-news"},
    {"category": "4. 動畫與遊戲", "name": "QooApp 新聞", "slug": "qooapp", "lang": "zh-tw", "mode": "digest", "url": "https://news.qoo-app.com/feed"},
    {"category": "4. 動畫與遊戲", "name": "AUTOMATON WEST", "slug": "automaton_west", "lang": "en", "mode": "translate", "url": "https://automaton-media.com/en/feed/"},
    {"category": "4. 動畫與遊戲", "name": "Fuwanovel", "slug": "fuwanovel", "lang": "en", "mode": "translate", "url": "https://fuwanovel.moe/feed/"},
    {"category": "4. 動畫與遊戲", "name": "BugBug.NEWS", "slug": "bugbug_news", "lang": "ja", "mode": "translate", "url": "https://www.bugbug.news/feed/"},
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

# Runtime state for Gemini client
_GEMINI_ABORT_REASON: Optional[str] = None
_DEAD_MODELS: Set[str] = set()
_LAST_USED_MODEL: Optional[str] = None


# =============================================================================
# Helpers
# =============================================================================

def log(msg: str) -> None:
    elapsed = time.monotonic() - START_MONO
    print(f"[{elapsed:6.1f}s] {msg}", flush=True)


def time_remaining() -> float:
    return TIME_BUDGET_SECONDS - (time.monotonic() - START_MONO)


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


def url_key(url: str) -> str:
    return hashlib.sha256(url.strip().encode("utf-8")).hexdigest()[:24]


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
            data = json.loads(local_path.read_text(encoding="utf-8"))
            log(f"[CACHE] Loaded local {filename} ({len(data)} records)")
            return data
        except Exception as exc:
            log(f"[WARN] Failed reading local cache {local_path}: {exc}")

    remote_url = f"{BASE_URL}/state/{filename}"
    try:
        r = requests.get(remote_url, headers=HEADERS, timeout=(5, 8))
        if r.status_code == 200:
            data = r.json()
            log(f"[CACHE] Restored {filename} from live GitHub Pages ({len(data)} records)")
            return data
    except Exception:
        pass
    log(f"[CACHE] Starting fresh for {filename}")
    return default


def save_json_state(filename: str, data: Any) -> None:
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    STATE_DIR.mkdir(parents=True, exist_ok=True)
    payload = json.dumps(data, ensure_ascii=False, indent=2)
    (CACHE_DIR / filename).write_text(payload, encoding="utf-8")
    (STATE_DIR / filename).write_text(payload, encoding="utf-8")


def load_fallback_xml(slug: str) -> Optional[str]:
    """Restores last known good XML from local Actions cache first, then live GitHub Pages."""
    local_xml = CACHE_FEEDS_DIR / f"{slug}.xml"
    if local_xml.exists():
        try:
            text = local_xml.read_text(encoding="utf-8")
            if "<rss" in text and "<item>" in text:
                return text
        except Exception:
            pass

    remote_url = f"{BASE_URL}/feeds/{slug}.xml"
    try:
        r = requests.get(remote_url, headers=HEADERS, timeout=(5, 8))
        if r.status_code == 200 and "<rss" in r.text and "<item>" in r.text:
            return r.text
    except Exception:
        pass
    return None


# =============================================================================
# Full-Text HTML Extractor & Ad-Banner Filter for s2twp feeds (e.g. 藍點網)
# =============================================================================

_VOID_TAGS = {"br", "hr", "img", "source", "wbr"}
_SKIP_TAGS = {"script", "style", "noscript", "iframe", "ins", "form", "button", "svg", "nav", "aside", "footer", "header"}
_ALLOWED_TAGS = {
    "p", "br", "hr", "h2", "h3", "h4", "ul", "ol", "li", "blockquote",
    "pre", "code", "strong", "b", "em", "i", "a", "img", "figure", "figcaption",
    "table", "thead", "tbody", "tr", "th", "td",
}
_CONTENT_CLASS_RE = re.compile(
    r"(?:^|\s)(?:entry-content|post-content|article-content|single-content|post_content|article_content)(?:\s|$)",
    re.IGNORECASE,
)
_NOISE_CLASS_RE = re.compile(
    r"(?:share|related|recommend|advert|ad-|ads-|adsbygoogle|comment|copyright|author-box|"
    r"post-nav|breadcrumb|toc|tag-list|widget|banner|promo|sponsor|special-message|tuijian|hot-rec)",
    re.IGNORECASE,
)
_AD_LINK_RE = re.compile(
    r"(?:/go(?:\?|/|$)|ourl\.co/|aliyun\.com|cloud\.tencent\.com|qcloud\.com|u\.jd\.com|"
    r"s\.click\.|bandwagon|racknerd|cloudcone|raksmart|vultr\.com|bwh8|aff=|cps=|promo)",
    re.IGNORECASE,
)
_AD_IMG_SRC_RE = re.compile(
    r"(?:(?:^|[/_-])(?:ad|ads|adv|gg|banner|promo|sponsor|vps|aliyun|tencent|qcloud|raksmart|racknerd|528)(?:[/_.-]|$)|"
    r"GG_Notice|/public/images/(?:favicon|logo|contact))",
    re.IGNORECASE,
)
_AD_IMG_ALT_RE = re.compile(
    r"(?:輕量伺服器|轻量服务器|伺服器補貨|服务器补货|VPS|528\s*元|99\s*元|立即選購|立即选购|限時搶購|限时抢购|推廣|推广|廣告|广告|雲主機|云主机)",
    re.IGNORECASE,
)
_PROMO_TEXT_RE = re.compile(
    r"(?:熱門推薦|热门推荐).{0,30}(?:VPS|伺服器|服务器)|(?:僅需|仅需)\s*99\s*元/年|(?:僅需|仅需)\s*528\s*元|庫存有限售完即止|库存有限售完即止",
    re.IGNORECASE,
)
_IMG_TAG_SRC_RE = re.compile(r'<img\b[^>]*\bsrc="([^"]+)"[^>]*>', re.IGNORECASE)
_META_OG_IMG_RE = re.compile(
    r'<meta\b[^>]*(?:property|name)=["\'](?:og:image|twitter:image)["\'][^>]*content=["\']([^"\']+)["\']|'
    r'<meta\b[^>]*content=["\']([^"\']+)["\'][^>]*(?:property|name)=["\'](?:og:image|twitter:image)["\']',
    re.IGNORECASE,
)


def _is_banner_dimensions(attr_map: Dict[str, str]) -> bool:
    try:
        w = int(re.sub(r"\D", "", attr_map.get("width", "")) or "0")
        h = int(re.sub(r"\D", "", attr_map.get("height", "")) or "0")
        if w >= 400 and 0 < h <= 180 and (w / h) >= 3.2:
            return True
    except Exception:
        pass
    return False


def _is_ad_image(src: str, alt: str, parent_href: str, seen_text_chars: int, attr_map: Dict[str, str]) -> bool:
    if not src or src.startswith("data:"):
        return True
    if _AD_IMG_SRC_RE.search(src):
        return True
    if alt and _AD_IMG_ALT_RE.search(alt):
        return True
    if parent_href and _AD_LINK_RE.search(parent_href):
        return True
    # Clickable banner right at the very top of entry-content before any article text
    if parent_href and seen_text_chars < 20:
        return True
    if _is_banner_dimensions(attr_map):
        return True
    return False


class _ArticleContentExtractor(HTMLParser):
    """Lightweight stdlib HTML parser that extracts clean WordPress/blog article body HTML without ad banners."""

    def __init__(self, base_url: str, target_mode: str = "class") -> None:
        super().__init__(convert_charrefs=False)
        self.base_url = base_url
        self.target_mode = target_mode  # "class" or "article"
        self.capturing = False
        self.capture_depth = 0
        self.skip_depth = 0
        self.done = False
        self.seen_text_chars = 0
        self.link_stack: List[str] = []
        self.chunks: List[str] = []

    def handle_starttag(self, tag: str, attrs: List[Tuple[str, Optional[str]]]) -> None:
        if self.done:
            return
        t = tag.lower()
        attr_map = {k.lower(): (v or "") for k, v in attrs}
        cls = attr_map.get("class", "")
        el_id = attr_map.get("id", "")

        if not self.capturing:
            if self.target_mode == "class" and t in ("div", "section", "article") and _CONTENT_CLASS_RE.search(cls):
                self.capturing = True
                self.capture_depth = 1
                return
            if self.target_mode == "article" and t == "article":
                self.capturing = True
                self.capture_depth = 1
                return
            return

        if t not in _VOID_TAGS:
            self.capture_depth += 1

        if self.skip_depth > 0:
            if t not in _VOID_TAGS:
                self.skip_depth += 1
            return

        if t in _SKIP_TAGS or _NOISE_CLASS_RE.search(f"{cls} {el_id}"):
            if t not in _VOID_TAGS:
                self.skip_depth = 1
            return

        if t not in _ALLOWED_TAGS:
            return

        if t == "img":
            src = (
                attr_map.get("data-original")
                or attr_map.get("data-src")
                or attr_map.get("data-lazy-src")
                or attr_map.get("src")
                or ""
            ).strip()
            src = urllib.parse.urljoin(self.base_url, src) if src else ""
            alt = attr_map.get("alt", "").strip()
            parent_href = self.link_stack[-1] if self.link_stack else ""
            if _is_ad_image(src, alt, parent_href, self.seen_text_chars, attr_map):
                return
            self.chunks.append(f'<img src="{html.escape(src, quote=True)}" alt="{html.escape(alt, quote=True)}" />')
        elif t == "a":
            href = (attr_map.get("href") or "").strip()
            resolved = urllib.parse.urljoin(self.base_url, href) if href and not href.lower().startswith("javascript:") else ""
            self.link_stack.append(resolved)
            if resolved:
                self.chunks.append(f'<a href="{html.escape(resolved, quote=True)}">')
            else:
                self.chunks.append("<a>")
        elif t in _VOID_TAGS:
            self.chunks.append(f"<{t} />")
        else:
            self.chunks.append(f"<{t}>")

    def handle_endtag(self, tag: str) -> None:
        if self.done or not self.capturing:
            return
        t = tag.lower()
        if t in _VOID_TAGS:
            return

        self.capture_depth -= 1
        if self.capture_depth <= 0:
            self.capturing = False
            self.done = True
            return

        if self.skip_depth > 0:
            self.skip_depth -= 1
            return

        if t == "a" and self.link_stack:
            self.link_stack.pop()

        if t in _ALLOWED_TAGS:
            self.chunks.append(f"</{t}>")

    def handle_data(self, data: str) -> None:
        if self.capturing and self.skip_depth == 0:
            self.seen_text_chars += len(data.strip())
            self.chunks.append(data)

    def handle_entityref(self, name: str) -> None:
        if self.capturing and self.skip_depth == 0:
            self.chunks.append(f"&{name};")

    def handle_charref(self, name: str) -> None:
        if self.capturing and self.skip_depth == 0:
            self.chunks.append(f"&#{name};")


def clean_empty_wrappers(body_html: str) -> str:
    cleaned = body_html
    for _ in range(3):
        cleaned = re.sub(r"<a\b[^>]*>\s*</a>", "", cleaned, flags=re.IGNORECASE)
        cleaned = re.sub(r"<(?:p|figure|div|strong|b|em|span)\b[^>]*>\s*(?:<br\s*/?>\s*)*</(?:p|figure|div|strong|b|em|span)>", "", cleaned, flags=re.IGNORECASE)
    return cleaned.strip()


def strip_promo_paragraphs(body_html: str) -> str:
    def _drop_if_promo(match: re.Match) -> str:
        block = match.group(0)
        if _PROMO_TEXT_RE.search(strip_html(block)):
            return ""
        return block

    cleaned = re.sub(r"<(?:p|blockquote|li)\b[^>]*>[\s\S]*?</(?:p|blockquote|li)>", _drop_if_promo, body_html, flags=re.IGNORECASE)
    return clean_empty_wrappers(cleaned)


def extract_og_image(page_html: str, base_url: str) -> Optional[str]:
    if not page_html:
        return None
    m = _META_OG_IMG_RE.search(page_html[:30000])
    if not m:
        return None
    raw = (m.group(1) or m.group(2) or "").strip()
    if not raw:
        return None
    resolved = urllib.parse.urljoin(base_url, html.unescape(raw))
    if _AD_IMG_SRC_RE.search(resolved):
        return None
    return resolved


def extract_article_body_html(page_html: str, base_url: str) -> Optional[str]:
    if not page_html:
        return None
    for mode in ("class", "article"):
        parser = _ArticleContentExtractor(base_url=base_url, target_mode=mode)
        try:
            parser.feed(page_html)
            parser.close()
        except Exception:
            continue
        body_html = strip_promo_paragraphs("".join(parser.chunks))
        if len(strip_html(body_html)) >= 45:
            return body_html
    return None


def strip_repeated_site_images(html_map: Dict[str, str], og_map: Dict[str, str]) -> Tuple[Dict[str, str], Dict[str, str], int]:
    """
    Deterministic site-wide banner killer: any image URL appearing across >= 2 distinct articles
    in the same feed is a rotating site banner/logo, never an article-specific illustration.
    """
    img_counter: collections.Counter = collections.Counter()
    for body_html in html_map.values():
        unique_srcs = set(_IMG_TAG_SRC_RE.findall(body_html))
        for src in unique_srcs:
            img_counter[src] += 1

    repeated_imgs = {src for src, cnt in img_counter.items() if cnt >= 2}

    og_counter = collections.Counter(og_map.values())
    repeated_ogs = {src for src, cnt in og_counter.items() if cnt >= 2} | repeated_imgs

    cleaned_html: Dict[str, str] = {}
    for link, body_html in html_map.items():
        if repeated_imgs:
            new_body = _IMG_TAG_SRC_RE.sub(
                lambda m: "" if m.group(1) in repeated_imgs else m.group(0),
                body_html,
            )
            cleaned_html[link] = clean_empty_wrappers(new_body)
        else:
            cleaned_html[link] = body_html

    cleaned_og = {link: src for link, src in og_map.items() if src and src not in repeated_ogs}
    return (cleaned_html, cleaned_og, len(repeated_imgs))


def _fetch_article_html(url: str) -> Optional[str]:
    try:
        resp = requests.get(url, headers=HTML_HEADERS, timeout=(6, 12), allow_redirects=True)
        if resp.status_code == 200 and resp.text:
            return resp.text
    except Exception:
        pass

    if curl_requests is not None:
        try:
            resp = curl_requests.get(url, impersonate="chrome", timeout=15, allow_redirects=True, headers=HTML_HEADERS)
            if resp.status_code == 200 and resp.text:
                return resp.text
        except Exception:
            pass
    return None


def populate_s2twp_fulltext(
    feed_cfg: Dict[str, Any],
    parsed: feedparser.FeedParserDict,
    fulltext_cache: Dict[str, Dict[str, Any]],
) -> Tuple[Dict[str, str], Dict[str, str], int]:
    """
    Fetches and converts full article HTML for s2twp feeds (cached by URL, schema-versioned).
    Also strips any rotating ad banners repeated across multiple articles.
    Returns (url_to_zh_tw_html_map, url_to_clean_og_image_map, fulltext_count).
    """
    now_iso = dt.datetime.now(dt.timezone.utc).isoformat()
    to_fetch: List[Tuple[str, str]] = []
    result_map: Dict[str, str] = {}
    og_map: Dict[str, str] = {}

    for entry in parsed.entries[:MAX_ITEMS_PER_MIRROR]:
        link = (entry.get("link") or "").strip()
        if not link:
            continue
        k = url_key(link)
        cached = fulltext_cache.get(k)
        if cached and cached.get("html") and cached.get("v") == FULLTEXT_SCHEMA_VERSION:
            result_map[link] = cached["html"]
            if cached.get("og_image"):
                og_map[link] = cached["og_image"]
        else:
            to_fetch.append((k, link))

    if to_fetch:
        log(f"[FULLTEXT] {feed_cfg['name']}: fetching {len(to_fetch)} article(s) (schema v{FULLTEXT_SCHEMA_VERSION})...")
        fetched_ok = 0

        def _worker(item: Tuple[str, str]) -> Tuple[str, str, Optional[str], Optional[str]]:
            k, link = item
            raw_page = _fetch_article_html(link)
            if not raw_page:
                return (k, link, None, None)
            extracted = extract_article_body_html(raw_page, base_url=link)
            og_img = extract_og_image(raw_page, base_url=link)
            if not extracted:
                return (k, link, None, og_img)
            return (k, link, convert_html_s2twp(extracted), og_img)

        with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
            for k, link, zh_html, og_img in pool.map(_worker, to_fetch):
                if zh_html:
                    fulltext_cache[k] = {
                        "v": FULLTEXT_SCHEMA_VERSION,
                        "url": link,
                        "html": zh_html,
                        "og_image": og_img or "",
                        "ts": now_iso,
                    }
                    result_map[link] = zh_html
                    if og_img:
                        og_map[link] = og_img
                    fetched_ok += 1

        log(f"[FULLTEXT] {feed_cfg['name']}: fetched & converted {fetched_ok}/{len(to_fetch)} article(s).")

    # Cross-article filter: drop any site-wide banner image repeated across >= 2 articles
    result_map, og_map, removed_banners = strip_repeated_site_images(result_map, og_map)
    if removed_banners > 0:
        log(f"[FULLTEXT] {feed_cfg['name']}: stripped {removed_banners} repeated banner image URL(s) across articles.")
        for link, clean_html in result_map.items():
            k = url_key(link)
            if k in fulltext_cache:
                fulltext_cache[k]["html"] = clean_html
                fulltext_cache[k]["og_image"] = og_map.get(link, "")

    return (result_map, og_map, len(result_map))


def prune_fulltext_cache(cache: Dict[str, Dict[str, Any]]) -> Dict[str, Dict[str, Any]]:
    cutoff = dt.datetime.now(dt.timezone.utc) - dt.timedelta(days=FULLTEXT_TTL_DAYS)
    kept: List[Tuple[str, Dict[str, Any], dt.datetime]] = []
    for k, v in cache.items():
        if v.get("v") != FULLTEXT_SCHEMA_VERSION:
            continue
        try:
            ts = dt.datetime.fromisoformat(v.get("ts", ""))
            if ts.tzinfo is None:
                ts = ts.replace(tzinfo=dt.timezone.utc)
            if ts >= cutoff:
                kept.append((k, v, ts))
        except Exception:
            kept.append((k, v, dt.datetime.now(dt.timezone.utc)))
    kept.sort(key=lambda x: x[2], reverse=True)
    return {k: v for k, v, _ in kept[:FULLTEXT_MAX_CACHE]}


# =============================================================================
# 3-Tier Feed Fetcher (requests -> curl_cffi -> Headless Playwright)
# =============================================================================

def _download_with_deadline(
    url: str,
    verify_ssl: bool = True,
    connect_timeout: int = FETCH_CONNECT_TIMEOUT,
    read_timeout: int = FETCH_READ_TIMEOUT,
    hard_deadline: int = FETCH_HARD_DEADLINE,
    extra_headers: Optional[Dict[str, str]] = None,
) -> bytes:
    deadline = time.monotonic() + hard_deadline
    req_headers = dict(HEADERS)
    if extra_headers:
        req_headers.update(extra_headers)
    with requests.get(
        url,
        headers=req_headers,
        timeout=(connect_timeout, read_timeout),
        stream=True,
        verify=verify_ssl,
    ) as resp:
        resp.raise_for_status()
        chunks = []
        total = 0
        for chunk in resp.iter_content(chunk_size=32768):
            if chunk:
                chunks.append(chunk)
                total += len(chunk)
                if total > FETCH_MAX_BYTES:
                    raise ValueError(f"Response exceeded {FETCH_MAX_BYTES} bytes")
            if time.monotonic() > deadline:
                raise TimeoutError(f"Hard deadline ({hard_deadline}s) exceeded")
        return b"".join(chunks)


def _fetch_via_curl_cffi(url: str, timeout_s: int = FETCH_HARD_DEADLINE) -> Tuple[Optional[feedparser.FeedParserDict], str]:
    """Tier-2 fallback using curl_cffi browser TLS fingerprint & HTTP/2 impersonation."""
    if curl_requests is None:
        return (None, "curl_cffi not installed")

    last_err = "unknown error"
    for profile in ("chrome", "safari"):
        try:
            resp = curl_requests.get(
                url,
                impersonate=profile,
                timeout=timeout_s,
                allow_redirects=True,
                headers={"Accept-Language": "zh-TW,zh;q=0.9,en-US;q=0.8,en;q=0.7"},
            )
            resp.raise_for_status()
            content = resp.content
            if len(content) > FETCH_MAX_BYTES:
                last_err = f"curl_cffi({profile}): exceeded {FETCH_MAX_BYTES} bytes"
                continue
            parsed = feedparser.parse(content)
            if parsed.entries:
                return (parsed, f"curl_cffi({profile})")
            last_err = f"curl_cffi({profile}): HTTP {resp.status_code} but 0 entries"
            if resp.status_code == 202:
                break
        except Exception as exc:
            err_str = str(exc)[:90]
            last_err = f"curl_cffi({profile}) {type(exc).__name__}: {err_str}"
            if "timed out" in err_str.lower() or "timeout" in type(exc).__name__.lower():
                break
    return (None, last_err)


def fetch_feed(cfg: Dict[str, Any]) -> Tuple[str, Optional[feedparser.FeedParserDict], str]:
    """Tier-1 (requests) + Tier-2 (curl_cffi). Returns (slug, parsed_or_none, status_note)."""
    slug = cfg["slug"]
    url = cfg["url"]
    name = cfg["name"]
    is_gov = ".gov.tw" in url.lower()
    t0 = time.monotonic()

    c_to = GOV_CONNECT_TIMEOUT if is_gov else FETCH_CONNECT_TIMEOUT
    r_to = GOV_READ_TIMEOUT if is_gov else FETCH_READ_TIMEOUT
    h_dl = GOV_HARD_DEADLINE if is_gov else FETCH_HARD_DEADLINE
    extra_h = {"Connection": "close"} if is_gov else None

    primary_err: Optional[str] = None
    try:
        try:
            content = _download_with_deadline(
                url, verify_ssl=True, connect_timeout=c_to, read_timeout=r_to, hard_deadline=h_dl, extra_headers=extra_h
            )
        except requests.exceptions.SSLError:
            content = _download_with_deadline(
                url, verify_ssl=False, connect_timeout=c_to, read_timeout=r_to, hard_deadline=h_dl, extra_headers=extra_h
            )

        parsed = feedparser.parse(content)
        if parsed.entries:
            dt_s = time.monotonic() - t0
            log(f"[FEED] OK   ({dt_s:4.1f}s, {len(parsed.entries):3d} items) {name}")
            return (slug, parsed, "OK")
        primary_err = "0 entries"
    except Exception as exc:
        primary_err = f"{type(exc).__name__}: {str(exc)[:100]}"

    # Tier-2 fallback via curl_cffi
    if curl_requests is not None:
        dt_mid = time.monotonic() - t0
        log(f"[FEED] RETRY({dt_mid:4.1f}s) {name} -> {primary_err} | trying curl_cffi...")
        cf_parsed, cf_note = _fetch_via_curl_cffi(url, timeout_s=h_dl)
        dt_s = time.monotonic() - t0
        if cf_parsed and cf_parsed.entries:
            log(f"[FEED] OK   ({dt_s:4.1f}s, {len(cf_parsed.entries):3d} items) {name} [{cf_note}]")
            return (slug, cf_parsed, cf_note)
        combined_err = f"{primary_err} | {cf_note}"
        log(f"[FEED] FAIL ({dt_s:4.1f}s) {name} -> {combined_err}")
        return (slug, None, combined_err)

    dt_s = time.monotonic() - t0
    log(f"[FEED] FAIL ({dt_s:4.1f}s) {name} -> {primary_err}")
    return (slug, None, primary_err)


def _launch_playwright_browser(p: Any) -> Tuple[Any, str]:
    """Launches headless Chromium using pre-installed Chrome if available, else bundled Chromium."""
    launch_args = [
        "--disable-blink-features=AutomationControlled",
        "--no-sandbox",
        "--disable-dev-shm-usage",
    ]
    chrome_bin = shutil.which("google-chrome") or shutil.which("google-chrome-stable")
    if chrome_bin:
        try:
            return (p.chromium.launch(executable_path=chrome_bin, headless=True, args=launch_args), "system-chrome")
        except Exception as exc:
            log(f"[PW] System Chrome launch failed ({exc}); falling back to bundled Chromium...")

    return (p.chromium.launch(headless=True, args=launch_args), "playwright-chromium")


def rescue_feeds_with_playwright(
    failed_cfgs: List[Dict[str, Any]],
    parsed_feeds: Dict[str, feedparser.FeedParserDict],
    fetch_notes: Dict[str, str],
) -> int:
    """
    Tier-3 rescue: runs a single headless Chromium instance sequentially for feeds blocked by
    AWS WAF JS challenges (HTTP 202) or strict browser checks. Returns count of rescued feeds.
    """
    if not failed_cfgs:
        return 0
    if sync_playwright is None:
        log("[PW] Playwright is not installed; skipping Tier-3 browser rescue.")
        return 0
    if time_remaining() < 75:
        log(f"[PW] Skipping Tier-3 rescue (only {time_remaining():.0f}s left in budget).")
        return 0

    rescued = 0
    log(f"[PW] Attempting Tier-3 Playwright rescue for {len(failed_cfgs)} failed feed(s)...")

    try:
        with sync_playwright() as p:
            browser, engine_label = _launch_playwright_browser(p)
            log(f"[PW] Browser launched ({engine_label})")

            for cfg in failed_cfgs:
                if time_remaining() < 55:
                    log("[PW] Stopping Tier-3 rescue early to preserve time budget.")
                    break

                slug = cfg["slug"]
                url = cfg["url"]
                name = cfg["name"]
                is_gov = ".gov.tw" in url.lower()
                nav_timeout_ms = 28000 if is_gov else 22000
                t0 = time.monotonic()

                context = browser.new_context(
                    user_agent=USER_AGENT,
                    locale="zh-TW",
                    timezone_id="Asia/Taipei",
                    ignore_https_errors=True,
                )
                context.add_init_script(
                    "Object.defineProperty(navigator, 'webdriver', {get: () => undefined});"
                )
                page = context.new_page()

                try:
                    resp = page.goto(url, wait_until="domcontentloaded", timeout=nav_timeout_ms)
                    init_status = resp.status if resp else 0
                    log(f"[PW] {name}: initial navigation HTTP {init_status} ({time.monotonic() - t0:.1f}s)")

                    if resp and init_status == 200:
                        try:
                            body = resp.body()
                            parsed = feedparser.parse(body)
                            if parsed.entries:
                                parsed_feeds[slug] = parsed
                                fetch_notes[slug] = "playwright"
                                rescued += 1
                                log(f"[PW] OK   ({time.monotonic() - t0:4.1f}s, {len(parsed.entries):3d} items) {name} [playwright]")
                                continue
                        except Exception:
                            pass

                    last_status = init_status
                    got_feed = False
                    for step in range(1, 8):
                        page.wait_for_timeout(2000)

                        try:
                            res = page.evaluate(
                                """async (targetUrl) => {
                                    const r = await fetch(targetUrl, {
                                        credentials: 'include',
                                        headers: {'Accept': 'application/rss+xml, application/xml, text/xml, */*'}
                                    });
                                    return {status: r.status, text: await r.text()};
                                }""",
                                url,
                            )
                            last_status = res.get("status", 0)
                            text = res.get("text") or ""
                            if last_status == 200 and text:
                                parsed = feedparser.parse(text.encode("utf-8"))
                                if parsed.entries:
                                    parsed_feeds[slug] = parsed
                                    fetch_notes[slug] = "playwright"
                                    rescued += 1
                                    got_feed = True
                                    log(
                                        f"[PW] OK   ({time.monotonic() - t0:4.1f}s, {len(parsed.entries):3d} items) "
                                        f"{name} [playwright solved at step {step}]"
                                    )
                                    break
                        except Exception:
                            try:
                                api_resp = context.request.get(url, timeout=12000)
                                last_status = api_resp.status
                                if last_status == 200:
                                    parsed = feedparser.parse(api_resp.body())
                                    if parsed.entries:
                                        parsed_feeds[slug] = parsed
                                        fetch_notes[slug] = "playwright"
                                        rescued += 1
                                        got_feed = True
                                        log(
                                            f"[PW] OK   ({time.monotonic() - t0:4.1f}s, {len(parsed.entries):3d} items) "
                                            f"{name} [playwright/req solved at step {step}]"
                                        )
                                        break
                            except Exception:
                                pass

                    if not got_feed:
                        cookie_names = [c.get("name", "") for c in context.cookies()]
                        pw_note = f"playwright: HTTP {last_status}, 0 entries (cookies={','.join(cookie_names[:4]) or 'none'})"
                        fetch_notes[slug] = f"{fetch_notes.get(slug, '')} | {pw_note}"
                        log(f"[PW] FAIL ({time.monotonic() - t0:4.1f}s) {name} -> {pw_note}")

                except Exception as exc:
                    pw_note = f"playwright {type(exc).__name__}: {str(exc)[:90]}"
                    fetch_notes[slug] = f"{fetch_notes.get(slug, '')} | {pw_note}"
                    log(f"[PW] FAIL ({time.monotonic() - t0:4.1f}s) {name} -> {pw_note}")
                finally:
                    try:
                        context.close()
                    except Exception:
                        pass

            browser.close()
    except Exception as exc:
        log(f"[PW] Playwright engine error: {type(exc).__name__}: {str(exc)[:140]}")

    return rescued


# =============================================================================
# Gemini OpenAI-Compatible Client
# =============================================================================

def call_gemini(
    system_prompt: str,
    user_prompt: str,
    temperature: float = 0.2,
    max_tokens: int = 8192,
    read_timeout: int = 60,
    tag: str = "gemini",
) -> Optional[str]:
    global _GEMINI_ABORT_REASON, _LAST_USED_MODEL

    if _GEMINI_ABORT_REASON:
        log(f"[GEMINI:{tag}] Skipped (prior abort: {_GEMINI_ABORT_REASON})")
        return None
    if not GEMINI_API_KEY:
        _GEMINI_ABORT_REASON = "GEMINI_API_KEY is missing"
        log(f"[ERROR] {_GEMINI_ABORT_REASON}")
        return None
    if time_remaining() < 25:
        _GEMINI_ABORT_REASON = "Time budget nearly exhausted"
        log(f"[WARN] {_GEMINI_ABORT_REASON}; stopping API calls to save progress.")
        return None

    headers = {
        "Authorization": f"Bearer {GEMINI_API_KEY}",
        "Content-Type": "application/json",
    }

    for model in GEMINI_MODELS:
        if model in _DEAD_MODELS:
            continue

        for attempt in range(1, 3):
            payload: Dict[str, Any] = {
                "model": model,
                "messages": [
                    {"role": "system", "content": system_prompt},
                    {"role": "user", "content": user_prompt},
                ],
                "temperature": temperature,
                "max_tokens": max_tokens,
            }

            t0 = time.monotonic()
            try:
                resp = requests.post(
                    GEMINI_ENDPOINT,
                    headers=headers,
                    json=payload,
                    timeout=(10, read_timeout),
                )
                dt_s = time.monotonic() - t0

                if resp.status_code == 200:
                    data = resp.json()
                    content = ((data.get("choices") or [{}])[0].get("message", {}).get("content") or "").strip()
                    if content:
                        _LAST_USED_MODEL = model
                        log(f"[GEMINI:{tag}] OK ({dt_s:.1f}s, {len(content)} chars, model={model})")
                        return content
                    log(f"[GEMINI:{tag}] Empty content ({dt_s:.1f}s, model={model})")
                    return None

                snippet = resp.text[:260].replace("\n", " ")
                log(f"[GEMINI:{tag}] HTTP {resp.status_code} ({dt_s:.1f}s, model={model}): {snippet}")

                if resp.status_code in (401, 403):
                    _GEMINI_ABORT_REASON = f"Auth/Permission error HTTP {resp.status_code}"
                    return None

                if resp.status_code == 404:
                    _DEAD_MODELS.add(model)
                    log(f"[GEMINI:{tag}] Marked {model} unavailable (404), trying next model...")
                    break

                if resp.status_code == 400:
                    break

                if resp.status_code == 429:
                    if attempt < 2 and time_remaining() > 40:
                        wait_s = 20
                        log(f"[GEMINI:{tag}] Rate-limited (429), sleeping {wait_s}s before retry...")
                        time.sleep(wait_s)
                        continue
                    break

                if resp.status_code in (500, 502, 503, 504):
                    if attempt < 2 and time_remaining() > 35:
                        wait_s = 6
                        log(f"[GEMINI:{tag}] Server busy ({resp.status_code}), sleeping {wait_s}s...")
                        time.sleep(wait_s)
                        continue
                    break

                return None
            except Exception as exc:
                dt_s = time.monotonic() - t0
                log(f"[GEMINI:{tag}] Request error ({dt_s:.1f}s, model={model}): {type(exc).__name__}: {str(exc)[:120]}")
                if attempt < 2 and time_remaining() > 35:
                    time.sleep(4)
                    continue
                break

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

    total_batches = (len(pending) + TRANSLATION_BATCH_SIZE - 1) // TRANSLATION_BATCH_SIZE
    log(f"[TRANS] Translating {len(pending)} new titles in {total_batches} batch(es) (batch_size={TRANSLATION_BATCH_SIZE})")

    for b_idx, i in enumerate(range(0, len(pending), TRANSLATION_BATCH_SIZE), start=1):
        if _GEMINI_ABORT_REASON or time_remaining() < 30:
            log(f"[TRANS] Stopping early at batch {b_idx}/{total_batches} (remaining time: {time_remaining():.0f}s)")
            break

        chunk = pending[i : i + TRANSLATION_BATCH_SIZE]
        req_obj = {str(idx): orig_title for idx, (_, _, orig_title) in enumerate(chunk)}
        user_prompt = json.dumps(req_obj, ensure_ascii=False)
        raw = call_gemini(
            sys_prompt,
            user_prompt,
            temperature=0.1,
            max_tokens=8192,
            read_timeout=60,
            tag=f"batch-{b_idx}/{total_batches}",
        )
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
            log(f"[TRANS] Batch {b_idx}/{total_batches}: {ok_count}/{len(chunk)} titles translated")
        else:
            log(f"[WARN] Batch {b_idx}/{total_batches}: failed to parse JSON response")

        if i + TRANSLATION_BATCH_SIZE < len(pending) and not _GEMINI_ABORT_REASON:
            time.sleep(TRANSLATION_BATCH_SLEEP)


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
# RSS 2.0 XML Serializer
# =============================================================================

def build_empty_placeholder_xml(feed_cfg: Dict[str, Any]) -> str:
    self_url = f"{BASE_URL}/feeds/{feed_cfg['slug']}.xml"
    return "\n".join([
        '<?xml version="1.0" encoding="UTF-8"?>',
        '<rss version="2.0" xmlns:atom="http://www.w3.org/2005/Atom">',
        "  <channel>",
        f"    <title>{xml_escape(clean_xml_text(feed_cfg['name']))}</title>",
        f"    <link>{xml_escape(clean_xml_text(feed_cfg['url']))}</link>",
        f'    <atom:link href="{xml_escape(self_url)}" rel="self" type="application/rss+xml" />',
        "    <description>Temporarily unavailable; waiting for next successful fetch.</description>",
        f"    <lastBuildDate>{format_rfc2822(dt.datetime.now(dt.timezone.utc))}</lastBuildDate>",
        "  </channel>",
        "</rss>",
        "",
    ])


def build_mirror_rss_xml(
    feed_cfg: Dict[str, Any],
    parsed: feedparser.FeedParserDict,
    title_map: Dict[str, str],
    fulltext_map: Optional[Dict[str, str]] = None,
    og_image_map: Optional[Dict[str, str]] = None,
) -> Tuple[str, int, int]:
    """Returns (xml_text, total_items, translated_items)."""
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

    total_items = 0
    translated_items = 0

    for entry in parsed.entries[:MAX_ITEMS_PER_MIRROR]:
        orig_title = html.unescape((entry.get("title") or "").strip())
        if not orig_title:
            continue
        total_items += 1
        link = (entry.get("link") or "").strip()
        guid = (entry.get("id") or link or orig_title).strip()
        pub_dt = parse_entry_dt(entry)
        author = (entry.get("author") or "").strip()

        if is_s2twp:
            final_title = CC_S2TWP.convert(orig_title)
            translated_items += 1
        else:
            zh = title_map.get(orig_title)
            if zh:
                final_title = f"{zh}｜{orig_title}"
                translated_items += 1
            else:
                final_title = orig_title

        summary_html = entry.get("summary") or entry.get("description") or ""
        content_html = ""
        if entry.get("content") and isinstance(entry.content, list):
            content_html = entry.content[0].get("value") or ""

        if is_s2twp:
            summary_html = convert_html_s2twp(summary_html)
            content_html = convert_html_s2twp(content_html)
            if author:
                author = CC_S2TWP.convert(author)
            if fulltext_map and link in fulltext_map:
                content_html = fulltext_map[link]
                # Remove any stray <img> inside summary so Feeder won't pick an ad image from <description>
                summary_html = re.sub(r"<img\b[^>]*>", "", summary_html, flags=re.IGNORECASE)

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

        added_media = set()
        if og_image_map and link in og_image_map:
            og_u = og_image_map[link]
            if og_u:
                lines.append(f'      <media:thumbnail url="{xml_escape(clean_xml_text(og_u))}" />')
                added_media.add(og_u)

        for thumb in entry.get("media_thumbnail") or []:
            u = thumb.get("url")
            if u and u not in added_media and not _AD_IMG_SRC_RE.search(u):
                lines.append(f'      <media:thumbnail url="{xml_escape(clean_xml_text(u))}" />')
                added_media.add(u)

        for mc in entry.get("media_content") or []:
            u = mc.get("url")
            if u and u not in added_media and not _AD_IMG_SRC_RE.search(u):
                mtype = mc.get("type") or ""
                type_attr = f' type="{xml_escape(clean_xml_text(mtype))}"' if mtype else ""
                lines.append(f'      <media:content url="{xml_escape(clean_xml_text(u))}"{type_attr} />')
                added_media.add(u)

        for enc in entry.get("enclosures") or []:
            u = enc.get("href") or enc.get("url")
            if u and u not in added_media and not _AD_IMG_SRC_RE.search(u):
                etype = enc.get("type") or "image/jpeg"
                elen = enc.get("length") or "0"
                lines.append(
                    f'      <enclosure url="{xml_escape(clean_xml_text(u))}" '
                    f'length="{xml_escape(str(elen))}" type="{xml_escape(clean_xml_text(etype))}" />'
                )
                added_media.add(u)

        lines.append("    </item>")

    lines.extend(["  </channel>", "</rss>", ""])
    return ("\n".join(lines), total_items, translated_items)


# =============================================================================
# Twice-Daily AI Digest Generator (06:40 & 20:40 CST)
# =============================================================================

def decide_digest_slot(
    now_tw: dt.datetime,
    existing_ids: set,
    clear_digests: bool = False,
) -> Optional[Tuple[str, str]]:
    force = os.environ.get("FORCE_DIGEST", "false").lower() == "true"
    date_str = now_tw.strftime("%Y-%m-%d")

    if force:
        stamp = now_tw.strftime("%Y-%m-%d-%H%M")
        return (f"digest-manual-{stamp}", f"{date_str} 測試總報（{now_tw.strftime('%H:%M')}）")

    if clear_digests:
        return None

    # Morning window: 06:30 ~ 09:20 CST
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


def round_robin_by_source(items_by_source: List[List[Dict[str, str]]], limit: int) -> List[Dict[str, str]]:
    """Interleaves articles fairly across all sources in a category so high-volume feeds do not crowd out others."""
    selected: List[Dict[str, str]] = []
    idx = 0
    while len(selected) < limit:
        added_any = False
        for bucket in items_by_source:
            if idx < len(bucket):
                selected.append(bucket[idx])
                added_any = True
                if len(selected) >= limit:
                    break
        if not added_any:
            break
        idx += 1
    return selected


def generate_digest_html(
    slot_label: str,
    recent_by_cat: Dict[str, List[Dict[str, str]]],
) -> Optional[str]:
    total_articles = sum(len(v) for v in recent_by_cat.values())
    if total_articles == 0:
        log("[WARN] No recent articles available for digest.")
        return None

    sections_text = []
    for cat, items in recent_by_cat.items():
        if not items:
            continue
        lines = [f"### {cat}"]
        for item in items:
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
        f"以下是過去 {DIGEST_LOOKBACK_HOURS} 小時內蒐集到的各分類新聞素材（共 {total_articles} 則）：\n\n"
        + "\n\n".join(sections_text)
    )

    raw = call_gemini(
        system_prompt,
        user_prompt,
        temperature=0.25,
        max_tokens=6000,
        read_timeout=75,
        tag="digest",
    )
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
        "    <description>每日 06:40 與 20:40（台灣時間）自動彙整 30 條精選來源的跨分類事實總報。</description>",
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
    fetch_summary: Dict[str, Any],
) -> str:
    rows = []
    for st in mirror_status:
        note = st.get("note", "OK")
        via = f"〔{html.escape(note)}〕" if st["ok"] and note != "OK" else ""
        if st["ok"]:
            if st["mode"] == "s2twp":
                ft_count = st.get("fulltext", 0)
                badge = f"OK（{st['count']} 篇／全文簡轉繁 {ft_count}）{via}"
            else:
                badge = f"OK（{st['count']} 篇／標題已譯 {st['translated']}）{via}"
            color = "#4ade80"
        elif st["fallback"]:
            badge = f"FALLBACK（沿用舊檔；{html.escape(note)}）"
            color = "#facc15"
        else:
            badge = f"FAIL（{html.escape(note)}）"
            color = "#f87171"

        mode_label = "全文簡轉繁 (OpenCC)" if st["mode"] == "s2twp" else "標題翻譯"
        rows.append(
            f"<tr>"
            f"<td>{html.escape(st['category'])}</td>"
            f"<td>{html.escape(st['name'])}</td>"
            f"<td>{mode_label}</td>"
            f"<td style='color:{color};font-weight:600'>{badge}</td>"
            f"<td><a href='feeds/{st['slug']}.xml'>feeds/{st['slug']}.xml</a></td>"
            f"</tr>"
        )

    latest_digest_title = html.escape(digests[0]["title"]) if digests else "尚未產出"
    model_info = html.escape(_LAST_USED_MODEL or "本輪未呼叫")
    abort_note = f"<div style='color:#facc15'><strong>API 備註：</strong>{html.escape(_GEMINI_ABORT_REASON)}</div>" if _GEMINI_ABORT_REASON else ""

    fetch_line = f"{fetch_summary['ok']} / {fetch_summary['total']} 成功"
    rescue_parts = []
    if fetch_summary.get("rescued_cffi", 0) > 0:
        rescue_parts.append(f"curl_cffi 救援 {fetch_summary['rescued_cffi']} 條")
    if fetch_summary.get("rescued_pw", 0) > 0:
        rescue_parts.append(f"Playwright 救援 {fetch_summary['rescued_pw']} 條")
    if rescue_parts:
        fetch_line += f"（含{'、'.join(rescue_parts)}）"

    failed_digest_html = ""
    if fetch_summary.get("failed_digest_only"):
        items = "、".join(
            f"{html.escape(x['name'])}（{html.escape(x['note'])}）"
            for x in fetch_summary["failed_digest_only"]
        )
        failed_digest_html = f"<div style='color:#f87171'><strong>總報直連源抓取失敗：</strong>{items}</div>"

    return f"""<!DOCTYPE html>
<html lang="zh-Hant">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  <title>Feeder RSS 自動化中繼站</title>
  <style>
    body {{ font-family: system-ui, -apple-system, sans-serif; background: #0f172a; color: #e2e8f0; max-width: 980px; margin: 2rem auto; padding: 0 1rem; line-height: 1.6; }}
    h1, h2 {{ color: #f8fafc; }}
    a {{ color: #38bdf8; text-decoration: none; }}
    a:hover {{ text-decoration: underline; }}
    .card {{ background: #1e293b; border-radius: 10px; padding: 1rem 1.25rem; margin-bottom: 1.5rem; overflow-x: auto; }}
    table {{ width: 100%; border-collapse: collapse; font-size: 0.92rem; }}
    th, td {{ text-align: left; padding: 0.6rem 0.5rem; border-bottom: 1px solid #334155; }}
    th {{ color: #94a3b8; }}
  </style>
</head>
<body>
  <h1>Feeder RSS 自動化中繼站</h1>
  <div class="card">
    <div><strong>最後更新（台灣時間）：</strong>{now_tw.strftime('%Y-%m-%d %H:%M:%S')}</div>
    <div><strong>本次抓稿統計：</strong>{fetch_line}</div>
    <div><strong>本次使用模型：</strong>{model_info}</div>
    <div><strong>每日重點總報：</strong><a href="feeds/daily_digest.xml">feeds/daily_digest.xml</a>（共保留 {len(digests)} 期，最新：{latest_digest_title}）</div>
    {failed_digest_html}
    {abort_note}
  </div>
  <h2>標題翻譯／簡轉繁鏡像來源（{len(mirror_status)} 條）</h2>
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
    clear_digests = os.environ.get("CLEAR_DIGESTS", "false").lower() == "true"

    log(
        f"[START] RSS pipeline started at {now_tw.strftime('%Y-%m-%d %H:%M:%S CST')} "
        f"(curl_cffi={'ON' if curl_requests else 'OFF'}, playwright={'ON' if sync_playwright else 'OFF'}, "
        f"clear_digests={clear_digests})"
    )

    FEEDS_DIR.mkdir(parents=True, exist_ok=True)
    STATE_DIR.mkdir(parents=True, exist_ok=True)
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    CACHE_FEEDS_DIR.mkdir(parents=True, exist_ok=True)

    trans_cache: Dict[str, Dict[str, Any]] = load_json_state("translations.json", {})
    fulltext_cache: Dict[str, Dict[str, Any]] = load_json_state("fulltext.json", {})
    if clear_digests:
        log("[DIGEST] CLEAR_DIGESTS=true -> resetting archived digests to empty list.")
        digests: List[Dict[str, Any]] = []
    else:
        digests = load_json_state("digests.json", [])

    existing_digest_ids = {d["id"] for d in digests if isinstance(d, dict) and "id" in d}

    digest_slot = decide_digest_slot(now_tw, existing_digest_ids, clear_digests=clear_digests)
    need_digest = digest_slot is not None
    log(f"[CONFIG] need_digest={need_digest} slot={digest_slot}")

    # 1. Parallel Tier-1 (requests) + Tier-2 (curl_cffi) fetch
    target_feeds = [cfg for cfg in FEEDS if need_digest or cfg["mode"] != "digest"]
    log(f"[FETCH] Fetching {len(target_feeds)} feeds in parallel (workers={FETCH_WORKERS})...")

    parsed_feeds: Dict[str, feedparser.FeedParserDict] = {}
    fetch_notes: Dict[str, str] = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=FETCH_WORKERS) as pool:
        future_map = {pool.submit(fetch_feed, cfg): cfg["slug"] for cfg in target_feeds}
        for fut in concurrent.futures.as_completed(future_map):
            slug, parsed, note = fut.result()
            fetch_notes[slug] = note
            if parsed:
                parsed_feeds[slug] = parsed

    # 1b. Sequential Tier-3 (Playwright) rescue ONLY for feeds that failed Tier-1 & Tier-2
    still_failed_cfgs = [cfg for cfg in target_feeds if cfg["slug"] not in parsed_feeds]
    rescued_pw = rescue_feeds_with_playwright(still_failed_cfgs, parsed_feeds, fetch_notes)

    rescued_cffi = sum(1 for slug in parsed_feeds if fetch_notes.get(slug, "").startswith("curl_cffi"))
    failed_digest_only = [
        {"name": cfg["name"], "note": fetch_notes.get(cfg["slug"], "fetch failed")}
        for cfg in target_feeds
        if cfg["mode"] == "digest" and cfg["slug"] not in parsed_feeds
    ]
    fetch_summary = {
        "ok": len(parsed_feeds),
        "total": len(target_feeds),
        "rescued_cffi": rescued_cffi,
        "rescued_pw": rescued_pw,
        "failed_digest_only": failed_digest_only,
    }
    log(
        f"[FETCH] Done: {len(parsed_feeds)}/{len(target_feeds)} feeds succeeded "
        f"(curl_cffi={rescued_cffi}, playwright={rescued_pw})."
    )

    # 2. Collect untranslated EN/JA titles across mirrored feeds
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

    log(f"[TRANS] Pending untranslated titles: {len(pending_trans)}")
    if pending_trans:
        translate_titles_batch(pending_trans, trans_cache)

    # 3. Write 13 mirrored XML files (with ad-stripped full-text s2twp for 藍點網 + local cache backup)
    mirror_status: List[Dict[str, Any]] = []
    for cfg in FEEDS:
        if cfg["mode"] not in ("translate", "s2twp"):
            continue
        slug = cfg["slug"]
        out_path = FEEDS_DIR / f"{slug}.xml"
        cache_xml_path = CACHE_FEEDS_DIR / f"{slug}.xml"
        parsed = parsed_feeds.get(slug)

        if parsed:
            tmap: Dict[str, str] = {}
            ft_map: Dict[str, str] = {}
            og_map: Dict[str, str] = {}
            ft_count = 0

            if cfg["mode"] == "translate":
                for entry in parsed.entries[:MAX_ITEMS_PER_MIRROR]:
                    orig = html.unescape((entry.get("title") or "").strip())
                    k = title_key(cfg["lang"], orig)
                    if k in trans_cache and trans_cache[k].get("zh"):
                        tmap[orig] = trans_cache[k]["zh"]
            elif cfg["mode"] == "s2twp" and cfg.get("fetch_fulltext"):
                ft_map, og_map, ft_count = populate_s2twp_fulltext(cfg, parsed, fulltext_cache)

            xml_text, total_items, trans_items = build_mirror_rss_xml(
                cfg, parsed, tmap, fulltext_map=ft_map, og_image_map=og_map
            )
            out_path.write_text(xml_text, encoding="utf-8")
            cache_xml_path.write_text(xml_text, encoding="utf-8")
            mirror_status.append({
                "category": cfg["category"],
                "name": cfg["name"],
                "slug": slug,
                "mode": cfg["mode"],
                "ok": True,
                "fallback": False,
                "count": total_items,
                "translated": trans_items,
                "fulltext": ft_count,
                "note": fetch_notes.get(slug, "OK"),
            })
        else:
            fallback_xml = load_fallback_xml(slug)
            if fallback_xml:
                out_path.write_text(fallback_xml, encoding="utf-8")
                cache_xml_path.write_text(fallback_xml, encoding="utf-8")
            else:
                out_path.write_text(build_empty_placeholder_xml(cfg), encoding="utf-8")
            mirror_status.append({
                "category": cfg["category"],
                "name": cfg["name"],
                "slug": slug,
                "mode": cfg["mode"],
                "ok": False,
                "fallback": bool(fallback_xml),
                "count": 0,
                "translated": 0,
                "fulltext": 0,
                "note": fetch_notes.get(slug, "fetch failed"),
            })

    # 4. Generate Twice-Daily AI Digest if due (fair round-robin across sources)
    if need_digest and digest_slot:
        digest_id, slot_label = digest_slot
        cutoff_utc = now_utc - dt.timedelta(hours=DIGEST_LOOKBACK_HOURS)
        cat_buckets: Dict[str, List[List[Dict[str, str]]]] = {}

        for cfg in FEEDS:
            cat = cfg["category"]
            cat_buckets.setdefault(cat, [])
            parsed = parsed_feeds.get(cfg["slug"])
            if not parsed:
                continue

            source_items: List[Dict[str, str]] = []
            undated_count = 0
            for entry in parsed.entries[:25]:
                orig_title = html.unescape((entry.get("title") or "").strip())
                link = (entry.get("link") or "").strip()
                if not orig_title or not link:
                    continue
                if cfg.get("filter_gambling") and GAMBLING_BLOCK_RE.search(orig_title):
                    continue

                pub_dt = parse_entry_dt(entry)
                if pub_dt:
                    if pub_dt < cutoff_utc:
                        continue
                else:
                    undated_count += 1
                    if undated_count > DIGEST_MAX_UNDATED_PER_SOURCE:
                        continue

                display_title = orig_title
                if cfg["mode"] == "s2twp":
                    display_title = CC_S2TWP.convert(orig_title)
                elif cfg["mode"] == "translate":
                    k = title_key(cfg["lang"], orig_title)
                    if k in trans_cache and trans_cache[k].get("zh"):
                        display_title = f"{trans_cache[k]['zh']} ({orig_title})"

                snippet = strip_html(entry.get("summary") or "")[:130]
                if cfg["mode"] == "s2twp" and snippet:
                    snippet = CC_S2TWP.convert(snippet)

                source_items.append({
                    "source": cfg["name"],
                    "title": display_title,
                    "link": link,
                    "snippet": snippet,
                })

            if source_items:
                cat_buckets[cat].append(source_items)

        recent_by_cat: Dict[str, List[Dict[str, str]]] = {
            cat: round_robin_by_source(buckets, DIGEST_MAX_PER_CATEGORY)
            for cat, buckets in cat_buckets.items()
        }
        log(
            "[DIGEST] Prepared items per category: "
            + ", ".join(f"{c.split('.')[0]}:{len(v)}" for c, v in recent_by_cat.items())
        )

        digest_html = generate_digest_html(slot_label, recent_by_cat)
        if digest_html:
            digests.insert(0, {
                "id": digest_id,
                "title": slot_label,
                "pubDate": format_rfc2822(now_tw),
                "html": digest_html,
            })
            digests = digests[:MAX_DIGEST_ARCHIVE]
            log(f"[DIGEST] Generated: {slot_label}")
        else:
            log("[WARN] Digest generation skipped or returned empty result.")

    # Always write daily_digest.xml, status dashboard, and .nojekyll
    (FEEDS_DIR / "daily_digest.xml").write_text(build_digest_rss_xml(digests), encoding="utf-8")
    (PUBLIC_DIR / "index.html").write_text(build_index_html(now_tw, mirror_status, digests, fetch_summary), encoding="utf-8")
    (PUBLIC_DIR / ".nojekyll").write_text("", encoding="utf-8")

    # Persist pruned caches & state
    trans_cache = prune_translation_cache(trans_cache)
    fulltext_cache = prune_fulltext_cache(fulltext_cache)
    save_json_state("translations.json", trans_cache)
    save_json_state("fulltext.json", fulltext_cache)
    save_json_state("digests.json", digests)

    log(f"[DONE] Translation cache: {len(trans_cache)}, Fulltext cache: {len(fulltext_cache)}, Digests archived: {len(digests)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
