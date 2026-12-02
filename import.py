import os
import re
import html
import hashlib
import json
import math
import time
import sqlite3
import threading
import feedparser
import requests
import random
import shutil
from collections import Counter, defaultdict
from urllib.parse import urljoin, urlparse, urlunparse
from xml.sax.saxutils import escape as xml_escape
from bs4 import BeautifulSoup
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta
from email.utils import format_datetime, parsedate_to_datetime

# --- KONFIGURASI PATH & DOMAIN OTOMATIS ---
DB_PATH = "database.sqlite"
RSS_FILE = "rss_list.txt"
KEYWORDS_FILE = "keywords.txt"
OUTPUT_DIR = "."
ARTIKEL_DIR = "artikel"
ITEMS_PER_PAGE = 200
MAX_DB_ARTICLES = 10000
DEFAULT_BATCH_SIZE = int(os.environ.get("BATCH_SIZE", "500"))
MAX_RUNTIME_MINUTES = int(os.environ.get("MAX_RUNTIME_MINUTES", "320"))
SCRAPE_RESERVE_MINUTES = int(os.environ.get("SCRAPE_RESERVE_MINUTES", "20"))
MIN_PUBLISH_DATE = os.environ.get("MIN_PUBLISH_DATE", "2026-11-01").strip()
DEFAULT_PLACEHOLDER_IMG = "https://via.placeholder.com/350x180/2563eb/ffffff?text=Global+News+Desk"

DB_LOCK = threading.Lock()

SITE_URL = os.environ.get("SITE_URL", "").strip()
FIREBASE_PROJECT_ID = os.environ.get("FIREBASE_PROJECT_ID", "").strip()
GH_REPO = os.environ.get("GITHUB_REPOSITORY", "")
GL_PROJECT_URL = os.environ.get("CI_PROJECT_URL", "")
GL_PAGES_URL = os.environ.get("CI_PAGES_URL", "")
GL_NS = os.environ.get("CI_PROJECT_NAMESPACE", "")
GL_PROJ = os.environ.get("CI_PROJECT_NAME", "")

if SITE_URL:
    BASE_URL = SITE_URL.rstrip("/")
elif FIREBASE_PROJECT_ID:
    BASE_URL = f"https://{FIREBASE_PROJECT_ID}.web.app"
elif "/" in GH_REPO:
    gh_owner, gh_name = GH_REPO.split("/", 1)
    if gh_name.lower() == f"{gh_owner.lower()}.github.io":
        BASE_URL = f"https://{gh_name.lower()}"
    else:
        BASE_URL = f"https://{gh_owner.lower()}.github.io/{gh_name}"
elif GL_PAGES_URL:
    BASE_URL = GL_PAGES_URL.rstrip("/")
elif GL_NS and GL_PROJ:
    BASE_URL = f"https://{GL_NS.lower()}.gitlab.io/{GL_PROJ}"
else:
    BASE_URL = "https://artikelsemua45.web.app"

HEADERS = {
    'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36'
}

EN_SYNONYMS = {
    r'\bannounced\b': ['unveiled', 'revealed', 'declared', 'confirmed'],
    r'\bannounces\b': ['unveils', 'reveals', 'introduces', 'confirms'],
    r'\bsaid\b': ['stated', 'noted', 'remarked', 'mentioned'],
    r'\bsays\b': ['states', 'notes', 'indicates', 'claims'],
    r'\bnew\b': ['latest', 'upcoming', 'newly introduced', 'fresh'],
    r'\bbig\b': ['major', 'significant', 'massive', 'substantial'],
    r'\bissue\b': ['problem', 'concern', 'glitch', 'matter'],
    r'\bissues\b': ['problems', 'concerns', 'complications', 'challenges'],
    r'\busers\b': ['customers', 'consumers', 'owners', 'people'],
    r'\bcompany\b': ['firm', 'tech giant', 'organization', 'manufacturer'],
    r'\blaunched\b': ['rolled out', 'introduced', 'released', 'debuted'],
    r'\blaunches\b': ['rolls out', 'introduces', 'releases', 'debuts'],
    r'\bplan\b': ['strategy', 'initiative', 'proposal', 'blueprint'],
    r'\bplans\b': ['aims', 'intends', 'prepares', 'looks'],
    r'\bshowed\b': ['demonstrated', 'indicated', 'highlighted', 'revealed'],
    r'\bshows\b': ['demonstrates', 'indicates', 'highlights', 'reveals'],
    r'\bupdate\b': ['upgrade', 'revision', 'enhancement', 'patch'],
    r'\bimportant\b': ['crucial', 'key', 'notable', 'vital'],
    r'\bquickly\b': ['rapidly', 'swiftly', 'promptly'],
    r'\bcurrently\b': ['presently', 'at the moment', 'right now']
}

CATEGORY_RULES = {
    "AI & Tech": ["ai", "openai", "claude", "gemini", "llm", "chatgpt", "robot", "software", "cloud", "google", "microsoft", "meta", "anthropic"],
    "Hardware & Chips": ["nvidia", "amd", "intel", "chip", "gpu", "cpu", "semiconductor", "tsmc", "processor", "laptop", "gaming"],
    "EV & Auto": ["ev", "electric", "tesla", "byd", "car", "suv", "vehicle", "battery", "autonomous", "waymo", "cybertruck", "motor"],
    "Gadgets": ["apple", "iphone", "android", "samsung", "pixel", "phone", "smartphone", "camera", "watch", "ipad", "macbook"],
    "Business & Policy": ["trump", "senate", "law", "investigation", "china", "tariff", "billion", "million", "ceo", "stock", "market", "sec", "trade"]
}

STOP_WORDS = {
    'the', 'and', 'for', 'with', 'that', 'this', 'from', 'its', 'are', 'was',
    'latest', 'update', 'report', 'news', 'breaking', 'new', 'how', 'why',
    'what', 'when', 'who', 'will', 'can', 'has', 'have', 'had', 'not', 'but',
    'out', 'about', 'into', 'over', 'after', 'more', 'your', 'you', 'all'
}

ADSTERRA_CODE = """
<div style="text-align:center; margin:20px 0;">
    <script type="text/javascript">
        atOptions = {
            'key' : 'f9e40eb3b3cd05f1038aac7b36b33ad2',
            'format' : 'iframe',
            'height' : 90,
            'width' : 728,
            'params' : {}
        };
    </script>
    <script type="text/javascript" src="https://upholdbrilliancerecast.com/f9e40eb3b3cd05f1038aac7b36b33ad2/invoke.js"></script>
</div>
"""


def create_slug(title, artikel_id):
    clean = re.sub(r'[^a-zA-Z0-9\s-]', '', str(title)).lower()
    slug = re.sub(r'[\s-]+', '-', clean).strip('-')
    if not slug:
        slug = "news-article"
    return f"{slug[:65]}-{artikel_id}.html"


def get_article_rel_url(title, artikel_id):
    return f"{ARTIKEL_DIR}/{create_slug(title, artikel_id)}"


def get_article_abs_url(title, artikel_id):
    return f"{BASE_URL}/{ARTIKEL_DIR}/{create_slug(title, artikel_id)}"


def get_category_filename(category_name):
    slug = re.sub(r'[^a-z0-9]+', '-', str(category_name).lower()).strip('-')
    return f"category-{slug or 'general'}.html"


def apply_synonym_spin(text):
    for pattern, replacements in EN_SYNONYMS.items():
        if re.search(pattern, text, flags=re.IGNORECASE):
            if random.random() < 0.6:
                rep = random.choice(replacements)

                def replace_match(match):
                    word = match.group(0)
                    if word.istitle():
                        return rep.capitalize()
                    elif word.isupper():
                        return rep.upper()
                    return rep

                text = re.sub(pattern, replace_match, text, count=1, flags=re.IGNORECASE)
    return text


def paraphrase_title(title):
    if not title or title == 'Tanpa Judul':
        return title
    spun_title = apply_synonym_spin(title.strip())
    prefixes = ["Latest Update: ", "Tech Report: ", "Industry News: ", "Breaking: "]
    if random.random() < 0.30 and not any(spun_title.startswith(p) for p in prefixes):
        spun_title = random.choice(prefixes) + spun_title
    return spun_title


def local_paraphrase(text_html):
    if not text_html:
        return text_html
    try:
        soup = BeautifulSoup(text_html, 'html.parser')
        paragraphs = soup.find_all('p')
        transition_phrases = [
            "According to recent reports, ",
            "Sources indicate that ",
            "In a recent development, ",
            "Industry observers note that ",
            "It has been revealed that ",
            "Recent findings suggest that "
        ]
        new_paragraphs = []
        for p in paragraphs:
            text = p.get_text().strip()
            if not text:
                continue
            text = apply_synonym_spin(text)
            sentences = [s.strip() for s in re.split(r'(?<=[.!?])\s+', text) if s.strip()]
            if sentences and len(sentences) > 1 and random.random() < 0.55:
                first_sent = sentences[0]
                if not first_sent.startswith(tuple(transition_phrases)):
                    if len(first_sent) > 1 and not first_sent[:2].isupper():
                        first_sent = first_sent[0].lower() + first_sent[1:]
                    sentences[0] = random.choice(transition_phrases) + first_sent
            modified_text = ' '.join(sentences)
            if not modified_text.endswith(('.', '!', '?')):
                modified_text += '.'
            new_paragraphs.append(f"<p>{modified_text}</p>")
        return "\n".join(new_paragraphs) if new_paragraphs else text_html
    except Exception:
        return text_html


def detect_category(title):
    title_lower = str(title).lower()
    for category, keywords in CATEGORY_RULES.items():
        if any(re.search(r'\b' + re.escape(kw) + r'\b', title_lower) for kw in keywords):
            return category
    return "General"


def detect_sentiment(title):
    title_lower = str(title).lower()
    positive_words = ['surge', 'jump', 'gain', 'growth', 'boost', 'success', 'win', 'positive', 'rise']
    warning_words = ['risk', 'threat', 'attack', 'crash', 'drop', 'warning', 'decline', 'vulnerability', 'lawsuit', 'issue']
    if any(w in title_lower for w in positive_words):
        return "📈 Bullish"
    elif any(w in title_lower for w in warning_words):
        return "⚠️ Warning"
    return "⚖️ Neutral"


def extract_source_domain(url):
    try:
        netloc = urlparse(str(url)).netloc.lower()
        netloc = re.sub(r'^www\.', '', netloc)
        parts = netloc.split('.')
        if len(parts) >= 2:
            name = parts[-2]
            special_names = {
                'theverge': 'The Verge',
                'techcrunch': 'TechCrunch',
                'arstechnica': 'Ars Technica',
                'engadget': 'Engadget',
                'wired': 'WIRED',
                'cnbc': 'CNBC',
                'bbc': 'BBC News',
                'cnn': 'CNN',
                'nytimes': 'NY Times',
                'reuters': 'Reuters',
                'bloomberg': 'Bloomberg',
                'huggingface': 'Hugging Face',
                'spring': 'PsyBlog',
                'delish': 'Delish'
            }
            return special_names.get(name, name.capitalize())
        return netloc or "News Source"
    except Exception:
        return "News Source"


def calculate_read_time(html_content):
    try:
        soup = BeautifulSoup(html_content, 'html.parser')
        for script in soup(["script", "style"]):
            script.decompose()
        plain = soup.get_text(" ", strip=True)
        words = plain.split()
        word_count = len(words)
        sentence_count = max(1, len(re.findall(r'[.!?]+', plain)))
        minutes = max(1, round(word_count / 200))
        return minutes, word_count, sentence_count
    except Exception:
        return 1, 150, 8


def get_depth_tier(word_count):
    if word_count < 150:
        return "⚡ Quick Read"
    elif word_count < 500:
        return "📖 Standard"
    return "📚 Deep Dive"


def generate_tldr(html_content):
    try:
        soup = BeautifulSoup(html_content, 'html.parser')
        body_div = soup.find('div', class_='article-body')
        paragraphs = body_div.find_all('p') if body_div else soup.find_all('p')
        valid_sents = []
        for p in paragraphs:
            txt = p.get_text().strip()
            if len(txt) > 50 and "read original article" not in txt.lower():
                sents = [s.strip() for s in re.split(r'(?<=[.!?])\s+', txt) if len(s.strip()) > 35]
                if sents:
                    valid_sents.append(sents[0])
            if len(valid_sents) >= 3:
                break
        if len(valid_sents) < 2:
            return ""
        bullets = "".join([f"<li style='margin-bottom:6px;'>{s}</li>" for s in valid_sents[:3]])
        return f"""
        <div class="tldr-box" style="background: rgba(37, 99, 235, 0.08); border-left: 4px solid #2563eb; padding: 14px 18px; border-radius: 8px; margin: 18px 0;">
            <div style="font-weight: 700; margin-bottom: 8px; color: #2563eb; font-size: 14px;">💡 Key Takeaways</div>
            <ul style="margin: 0; padding-left: 18px; font-size: 14px; line-height: 1.6;">{bullets}</ul>
        </div>
        """
    except Exception:
        return ""


def generate_table_of_contents(html_content, artikel_id, is_standalone=False):
    try:
        soup = BeautifulSoup(html_content, 'html.parser')
        body_div = soup.find('div', class_='article-body')
        if not body_div:
            return html_content
        paragraphs = [p for p in body_div.find_all('p') if "read original article" not in p.get_text().lower()]
        if len(paragraphs) < 5:
            return html_content

        mid_idx = len(paragraphs) // 2
        paragraphs[0]['id'] = f"sec-start-{artikel_id}"
        paragraphs[mid_idx]['id'] = f"sec-mid-{artikel_id}"
        paragraphs[-1]['id'] = f"sec-end-{artikel_id}"

        onclick_attr = "" if is_standalone else f'onclick="jumpToSection(event, \'sec-start-{artikel_id}\')"'
        onclick_mid = "" if is_standalone else f'onclick="jumpToSection(event, \'sec-mid-{artikel_id}\')"'
        onclick_end = "" if is_standalone else f'onclick="jumpToSection(event, \'sec-end-{artikel_id}\')"'

        toc_html = f"""
        <div style="display:flex; flex-wrap:wrap; align-items:center; gap:8px; margin:12px 0 18px 0; padding:10px 14px; border:1px solid var(--border, #e2e8f0); border-radius:8px; font-size:13px;">
            <strong style="color:var(--text-muted, #64748b);">📑 Quick Jump:</strong>
            <a href="#sec-start-{artikel_id}" {onclick_attr} style="color:var(--primary, #2563eb); text-decoration:none; font-weight:600;">1. Overview</a>
            <span style="color:var(--text-muted, #64748b);">•</span>
            <a href="#sec-mid-{artikel_id}" {onclick_mid} style="color:var(--primary, #2563eb); text-decoration:none; font-weight:600;">2. Key Details</a>
            <span style="color:var(--text-muted, #64748b);">•</span>
            <a href="#sec-end-{artikel_id}" {onclick_end} style="color:var(--primary, #2563eb); text-decoration:none; font-weight:600;">3. Closing Notes</a>
        </div>
        """
        return toc_html + str(soup)
    except Exception:
        return html_content


def extract_trending_topics(chunk, top_n=10):
    word_counts = Counter()
    for row in chunk:
        words = re.findall(r'\b[A-Za-z]{4,}\b', str(row[1]))
        for w in words:
            wl = w.lower()
            if wl not in STOP_WORDS:
                word_counts[w.capitalize()] += 1
    top_words = [word for word, count in word_counts.most_common(top_n) if count >= 2]
    if not top_words:
        return ""
    tags_html = "".join([
        f'<button class="trend-tag" onclick="searchTopic(\'{w.lower()}\')">🔥 #{w}</button>'
        for w in top_words
    ])
    return f"""
    <div class="trending-bar">
        <span style="font-size:12px; font-weight:700; color:var(--text-muted); margin-right:4px;">POPULAR TAGS:</span>
        {tags_html}
    </div>
    """


def generate_breaking_ticker(chunk, limit=6):
    latest = sorted(chunk, key=lambda x: x[0], reverse=True)[:limit]
    if not latest:
        return ""
    links = "".join([
        f'<a class="ticker-item" href="{get_article_rel_url(row[1], row[0])}" style="text-decoration:none;">⚡ #{row[0]} {row[1]}</a>'
        for row in latest
    ])
    return f"""
    <div class="ticker-wrap">
        <div class="ticker-label">BREAKING</div>
        <div class="ticker-scroll">
            <div class="ticker-track">{links}{links}</div>
        </div>
    </div>
    """


def build_related_index(rows):
    """Bangun inverted index kata satu kali agar pencarian artikel terkait berjalan O(1) kandidat."""
    row_titles = {}
    row_words = {}
    inverted = defaultdict(list)
    for row in rows:
        r_id, r_judul = row[0], row[1]
        words = {w for w in re.findall(r'\b[a-z]{3,}\b', str(r_judul).lower()) if w not in STOP_WORDS}
        row_titles[r_id] = r_judul
        row_words[r_id] = words
        for w in words:
            inverted[w].append(r_id)
    return row_titles, row_words, inverted


def get_related_articles_links(current_id, current_title, all_rows, limit=4, is_inside_subdir=True, related_index=None):
    if related_index is None:
        related_index = build_related_index(all_rows)
    row_titles, row_words, inverted = related_index

    current_words = row_words.get(current_id)
    if current_words is None:
        current_words = {w for w in re.findall(r'\b[a-z]{3,}\b', str(current_title).lower()) if w not in STOP_WORDS}

    overlap_counts = Counter()
    for w in current_words:
        for cand_id in inverted.get(w, ()):
            if cand_id != current_id:
                overlap_counts[cand_id] += 1

    if overlap_counts:
        top_ids = [
            cid for cid, _ in sorted(
                overlap_counts.items(),
                key=lambda x: (x[1], x[0]),
                reverse=True
            )[:limit]
        ]
    else:
        top_ids = [r[0] for r in all_rows if r[0] != current_id][:limit]

    if not top_ids:
        return ""

    items_html = ""
    for r_id in top_ids:
        r_judul = row_titles.get(r_id, "")
        slug_href = create_slug(r_judul, r_id) if is_inside_subdir else get_article_rel_url(r_judul, r_id)
        items_html += f"""
        <a href="{slug_href}" style="display:block; width:100%; box-sizing:border-box; text-align:left; text-decoration:none; background:transparent; border:1px solid var(--border, #e2e8f0); padding:10px 14px; border-radius:8px; margin-bottom:8px; color:var(--text-main, #1e293b); font-size:14px; font-weight:600; transition:0.2s;">
            📰 #{r_id}. {r_judul}
        </a>
        """
    return f"""
    <div style="margin-top: 28px; padding-top: 18px; border-top: 1px dashed var(--border, #e2e8f0);">
        <h3 style="font-size: 16px; margin: 0 0 12px 0; color: var(--text-main, #1e293b);">🔗 Related Articles</h3>
        {items_html}
    </div>
    """


def generate_news_schema(chunk, page_url):
    item_list = []
    for idx, item in enumerate(chunk[:20], 1):
        artikel_id, judul, _, gambar, tanggal_publish, _, _ = item
        entry = {
            "@type": "ListItem",
            "position": idx,
            "item": {
                "@type": "NewsArticle",
                "headline": judul[:110],
                "url": get_article_abs_url(judul, artikel_id),
                "datePublished": tanggal_publish or datetime.now().isoformat(),
                "dateModified": tanggal_publish or datetime.now().isoformat(),
                "author": {"@type": "Person", "name": "Global News Desk Editor"},
                "publisher": {
                    "@type": "NewsMediaOrganization",
                    "name": "Global News Desk",
                    "logo": {"@type": "ImageObject", "url": f"{BASE_URL}/favicon.ico"}
                },
                "image": validate_image_url(gambar)
            }
        }
        item_list.append(entry)

    breadcrumb = {
        "@context": "https://schema.org",
        "@type": "BreadcrumbList",
        "itemListElement": [
            {"@type": "ListItem", "position": 1, "name": "Home", "item": f"{BASE_URL}/"},
            {"@type": "ListItem", "position": 2, "name": "Catalog", "item": page_url}
        ]
    }

    itemListSchema = {
        "@context": "https://schema.org",
        "@type": "ItemList",
        "itemListElement": item_list
    }
    return f'<script type="application/ld+json">{json.dumps(itemListSchema, ensure_ascii=False)}</script>\n<script type="application/ld+json">{json.dumps(breadcrumb, ensure_ascii=False)}</script>'


def generate_json_api_export(rows):
    api_dir = os.path.join(OUTPUT_DIR, "api")
    os.makedirs(api_dir, exist_ok=True)
    api_data = []
    for row in rows:
        artikel_id, judul, konten, gambar, tanggal_publish, tanggal_update, link = row
        soup = BeautifulSoup(konten, 'html.parser')
        plain_text = soup.get_text(" ", strip=True)
        api_data.append({
            "id": artikel_id,
            "title": judul,
            "url": get_article_abs_url(judul, artikel_id),
            "source_link": link,
            "image": validate_image_url(gambar),
            "category": detect_category(judul),
            "sentiment": detect_sentiment(judul),
            "source": extract_source_domain(link),
            "published": tanggal_publish,
            "snippet": plain_text[:200]
        })
    with open(os.path.join(api_dir, "articles.json"), "w", encoding="utf-8") as f:
        json.dump(api_data, f, indent=2, ensure_ascii=False)


def generate_rss_feeds_per_category(rows):
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    now_rfc = format_datetime(datetime.now())

    latest_rows = sorted(rows, key=lambda x: x[0], reverse=True)[:30]
    items_xml = []
    for row in latest_rows:
        artikel_id, judul, konten, _, _, _, _ = row
        soup = BeautifulSoup(konten, 'html.parser')
        desc = soup.get_text(" ", strip=True)[:280]
        safe_title = judul.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
        safe_desc = desc.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
        item_url = get_article_abs_url(judul, artikel_id)
        items_xml.append(f"""
        <item>
            <title>{safe_title}</title>
            <link>{item_url}</link>
            <guid>{item_url}</guid>
            <description>{safe_desc}...</description>
        </item>""")

    main_rss = f"""<?xml version="1.0" encoding="UTF-8" ?>
<rss version="2.0">
<channel>
    <title>Portal Berita Interaktif - Latest News Feed</title>
    <link>{BASE_URL}/</link>
    <description>Daily curated technology, automotive, and business news.</description>
    <lastBuildDate>{now_rfc}</lastBuildDate>
    {''.join(items_xml)}
</channel>
</rss>"""
    main_rss = inject_websub_hub_into_rss(main_rss)
    with open(os.path.join(OUTPUT_DIR, "feed.xml"), "w", encoding="utf-8") as f:
        f.write(main_rss)

    for cat in CATEGORY_RULES.keys():
        cat_rows = [r for r in rows if detect_category(r[1]) == cat][:15]
        if not cat_rows:
            continue
        cat_items = []
        for row in cat_rows:
            artikel_id, judul, konten, _, _, _, _ = row
            soup = BeautifulSoup(konten, 'html.parser')
            desc = soup.get_text(" ", strip=True)[:280]
            safe_title = judul.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
            safe_desc = desc.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
            item_url = get_article_abs_url(judul, artikel_id)
            cat_items.append(f"""
            <item>
                <title>{safe_title}</title>
                <link>{item_url}</link>
                <guid>{item_url}</guid>
                <description>{safe_desc}...</description>
            </item>""")

        cat_filename = f"feed-{cat.lower().replace(' & ', '-').replace(' ', '-')}.xml"
        cat_rss = f"""<?xml version="1.0" encoding="UTF-8" ?>
<rss version="2.0">
<channel>
    <title>Portal Berita - {cat}</title>
    <link>{BASE_URL}/</link>
    <description>Curated news feed for {cat}.</description>
    <lastBuildDate>{now_rfc}</lastBuildDate>
    {''.join(cat_items)}
</channel>
</rss>"""
        with open(os.path.join(OUTPUT_DIR, cat_filename), "w", encoding="utf-8") as f:
            f.write(cat_rss)


def init_db():
    db_dir = os.path.dirname(DB_PATH)
    if db_dir:
        os.makedirs(db_dir, exist_ok=True)
    conn = sqlite3.connect(DB_PATH, timeout=30)
    cursor = conn.cursor()
    cursor.execute("PRAGMA journal_mode=WAL;")
    cursor.execute("PRAGMA synchronous=NORMAL;")
    cursor.execute("""
        CREATE TABLE IF NOT EXISTS artikel (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            link TEXT UNIQUE,
            judul TEXT,
            konten TEXT,
            gambar TEXT,
            tanggal_publish TEXT,
            tanggal_update TEXT
        )
    """)
    cursor.execute(f"DELETE FROM artikel WHERE id NOT IN (SELECT id FROM artikel ORDER BY id DESC LIMIT {MAX_DB_ARTICLES})")
    conn.commit()

    cursor.execute("PRAGMA table_info(artikel)")
    columns = [col[1] for col in cursor.fetchall()]
    if 'gambar' not in columns:
        cursor.execute("ALTER TABLE artikel ADD COLUMN gambar TEXT")
    if 'tanggal_publish' not in columns:
        cursor.execute("ALTER TABLE artikel ADD COLUMN tanggal_publish TEXT")
    if 'tanggal_update' not in columns:
        cursor.execute("ALTER TABLE artikel ADD COLUMN tanggal_update TEXT")
    conn.commit()
    conn.close()


def enforce_sqlite_size_limit(db_path=DB_PATH, max_mb=45):
    """Memastikan ukuran file SQLite tetap di bawah max_mb (default 45 MB) agar aman untuk git push GitHub."""
    if not os.path.exists(db_path):
        return 0
    max_bytes = int(max_mb) * 1024 * 1024
    try:
        conn = sqlite3.connect(db_path, timeout=30)
        conn.execute("PRAGMA wal_checkpoint(TRUNCATE);")
        conn.execute("PRAGMA journal_mode=DELETE;")
        conn.execute("VACUUM;")
        conn.close()

        while os.path.exists(db_path) and os.path.getsize(db_path) > max_bytes:
            conn = sqlite3.connect(db_path, timeout=30)
            cur = conn.cursor()
            cur.execute("SELECT COUNT(*) FROM artikel")
            total = int(cur.fetchone()[0])
            if total <= 200:
                conn.close()
                break
            delete_count = max(100, total // 6)
            cur.execute(
                "DELETE FROM artikel WHERE id IN (SELECT id FROM artikel ORDER BY id ASC LIMIT ?)",
                (delete_count,),
            )
            conn.commit()
            conn.execute("VACUUM;")
            conn.close()
        return os.path.getsize(db_path) if os.path.exists(db_path) else 0
    except Exception:
        return 0


def export_backend_reports(total_baru, total_duplikat):
    try:
        backup_path = os.path.join(OUTPUT_DIR, "database_backup.sqlite")
        if os.path.exists(backup_path):
            os.remove(backup_path)

        db_bytes = enforce_sqlite_size_limit(DB_PATH, max_mb=45)

        report = {
            "lastBuild": datetime.now().isoformat(),
            "totalNewArticles": total_baru,
            "totalDuplicates": total_duplikat,
            "totalDatabaseArticles": count_database_articles(DB_PATH),
            "databaseSizeMB": round(db_bytes / (1024 * 1024), 2) if db_bytes else 0,
            "status": "Success"
        }
        with open(os.path.join(OUTPUT_DIR, "scrape_report.json"), "w", encoding="utf-8") as f:
            json.dump(report, f, indent=2)

        manifest = {
            "name": "Portal Berita Interaktif Pro",
            "short_name": "SmartReader",
            "start_url": "index.html",
            "display": "standalone",
            "background_color": "#0f172a",
            "theme_color": "#2563eb",
            "icons": [{"src": "favicon.ico", "sizes": "64x64 32x32 24x24 16x16", "type": "image/x-icon"}]
        }
        with open(os.path.join(OUTPUT_DIR, "manifest.json"), "w", encoding="utf-8") as f:
            json.dump(manifest, f, indent=2)
    except Exception:
        pass


def fetch_feed_safely(feed_url, timeout=12):
    """Ambil RSS menggunakan requests+timeout agar server feed lambat tidak membuat worker hang."""
    try:
        resp = requests.get(feed_url, headers=HEADERS, timeout=timeout)
        if resp.status_code != 200 or not resp.content:
            return None
        return feedparser.parse(resp.content)
    except Exception:
        return None


def extract_full_content(url):
    try:
        response = requests.get(url, headers=HEADERS, timeout=10)
        if response.status_code != 200:
            return None, None, None

        soup = BeautifulSoup(response.text, 'html.parser')

        image_url = None
        og_image = soup.find('meta', property='og:image') or soup.find('meta', attrs={'name': 'og:image'})
        if og_image and og_image.get('content'):
            image_url = og_image['content']
        image_url = validate_image_url(image_url)

        tanggal = None
        for meta_prop in ['article:published_time', 'article:modified_time', 'datePublished', 'date']:
            meta = soup.find('meta', property=meta_prop) or soup.find('meta', attrs={'name': meta_prop})
            if meta and meta.get('content'):
                tanggal = meta['content']
                break

        for element in soup(["script", "style", "nav", "footer", "header", "aside"]):
            element.decompose()

        content_container = soup.find('article') or soup.find('div', class_=re.compile('content|post|article|body|entry', re.I))

        paragraphs = []
        if content_container:
            paragraphs = content_container.find_all(['p', 'h2', 'h3', 'li'])
        if not paragraphs:
            paragraphs = soup.find_all('p')

        full_text = []
        for p in paragraphs:
            text = p.get_text().strip()
            if len(text) > 30 and not any(x in text.lower() for x in ['cookie', 'privacy policy', 'subscribe', 'all rights reserved', 'terms of use', 'sign up', 'log in', 'copyright']):
                if p.name in ['h2', 'h3']:
                    full_text.append(f"<{p.name} style='margin-top:16px; margin-bottom:8px;'>{text}</{p.name}>")
                elif p.name == 'li':
                    full_text.append(f"<li>{text}</li>")
                else:
                    full_text.append(f"<p>{text}</p>")

        if not full_text:
            return None, image_url, tanggal

        resolved_html = resolve_relative_urls("\n".join(full_text), url)
        cleaned_html = sanitize_html_content(resolved_html)
        return cleaned_html, image_url, tanggal
    except Exception:
        return None, None, None


def load_keywords(file_path=KEYWORDS_FILE):
    """Memuat daftar keyword dari keywords.txt (satu keyword per baris) & compile regex cepat."""
    if not os.path.exists(file_path):
        return [], None
    seen = set()
    keywords = []
    with open(file_path, "r", encoding="utf-8-sig") as f:
        for line in f:
            kw = line.strip()
            if not kw or kw.startswith("#"):
                continue
            kl = kw.lower()
            if kl not in seen:
                seen.add(kl)
                keywords.append(kw)
    if not keywords:
        return [], None
    sorted_kws = sorted(keywords, key=lambda x: len(x), reverse=True)
    pattern = re.compile(r'\b(?:' + '|'.join(re.escape(k) for k in sorted_kws) + r')\b', re.IGNORECASE)
    kw_map = {k.lower(): k for k in keywords}
    return (keywords, (pattern, kw_map)), len(keywords)


def match_keyword(title, content_text, kw_bundle):
    """Mencocokkan artikel dengan 10.000+ keyword dalam sekali scan regex."""
    if not kw_bundle:
        return None
    pattern, kw_map = kw_bundle
    m = pattern.search(str(title or ""))
    if m:
        return kw_map.get(m.group(0).lower(), m.group(0))
    m = pattern.search(str(content_text or ""))
    if m:
        return kw_map.get(m.group(0).lower(), m.group(0))
    return None


def is_published_since(date_str=None, entry=None, min_date_str=MIN_PUBLISH_DATE):
    """Memastikan tanggal terbit artikel >= min_date_str (default: 2026-11-01)."""
    if not min_date_str:
        return True
    try:
        min_dt = datetime.fromisoformat(min_date_str[:10])
    except Exception:
        return True

    candidates = []
    if date_str:
        candidates.append(str(date_str).strip())
    if entry is not None:
        for key in ("published_parsed", "updated_parsed"):
            tp = entry.get(key)
            if tp:
                try:
                    return datetime(*tp[:6]) >= min_dt
                except Exception:
                    pass
        for key in ("published", "updated"):
            val = entry.get(key)
            if val:
                candidates.append(str(val).strip())

    for raw in candidates:
        try:
            dt = datetime.fromisoformat(raw.replace("Z", "+00:00")).replace(tzinfo=None)
            return dt >= min_dt
        except Exception:
            pass
        try:
            dt = parsedate_to_datetime(raw).replace(tzinfo=None)
            return dt >= min_dt
        except Exception:
            pass
    return True


def process_single_feed(feed_url, kw_bundle=None, shared_titles=None, shared_hashes=None, shared_links=None, scrape_deadline=None):
    feed_url = feed_url.strip()
    if not feed_url or feed_url.startswith("#"):
        return 0, 0
    baru = 0
    duplikat = 0
    try:
        feed = fetch_feed_safely(feed_url)
        if not feed or not getattr(feed, "entries", None):
            return 0, 0

        for entry in filter_recent_feed_entries(feed.entries, max_entries_per_feed=15):
            if scrape_deadline and time.monotonic() >= scrape_deadline:
                break
            raw_link = entry.get('link', '')
            link = strip_tracking_params(raw_link)
            raw_judul = normalize_article_title(entry.get('title', 'No Title'))
            if not link or not is_valid_http_url(link):
                continue

            if shared_links is not None:
                with DB_LOCK:
                    exists = link in shared_links
            else:
                with DB_LOCK:
                    conn = sqlite3.connect(DB_PATH, timeout=30)
                    cursor = conn.cursor()
                    cursor.execute("SELECT id FROM artikel WHERE link = ?", (link,))
                    exists = cursor.fetchone() is not None
                    conn.close()

            if exists:
                duplikat += 1
                continue

            if not is_published_since(None, entry):
                continue

            full_text_html, image_url, tanggal = extract_full_content(link)
            if not full_text_html:
                continue
            if tanggal and not is_published_since(tanggal, entry):
                continue
            full_text_html = build_rss_entry_summary_fallback_guard(full_text_html)
            if (
                is_thin_content(full_text_html, min_words=350)
                or not has_minimum_paragraph_structure(full_text_html, min_paragraphs=4)
                or not filter_non_english_gibberish(full_text_html)
            ):
                continue
            image_url = validate_image_url(image_url)

            matched_kw = None
            if kw_bundle:
                plain_body_check = BeautifulSoup(full_text_html, 'html.parser').get_text(" ", strip=True)
                matched_kw = match_keyword(raw_judul, plain_body_check, kw_bundle)
                if not matched_kw:
                    continue

            judul = normalize_article_title(paraphrase_title(raw_judul))
            if matched_kw and matched_kw.lower() not in judul.lower():
                judul = normalize_article_title(f"{matched_kw.title()}: {judul}")

            content_hash = compute_content_hash(full_text_html)
            with DB_LOCK:
                if shared_hashes is not None and is_duplicate_content_hash(content_hash, shared_hashes):
                    duplikat += 1
                    continue
                if shared_titles is not None and is_duplicate_by_title_similarity(judul, shared_titles):
                    duplikat += 1
                    continue

            print(f"[*] Paraphrasing (EN) [KW: {matched_kw or 'ALL'}]: {judul[:45]}...")
            full_text_html = sanitize_html_content(local_paraphrase(full_text_html))

            if not tanggal:
                published_parsed = entry.get('published_parsed')
                if published_parsed:
                    tanggal = datetime(*published_parsed[:6]).isoformat()
                else:
                    tanggal = datetime.now().isoformat()
            tanggal_update = datetime.now().isoformat()
            img_tag = f'<div style="text-align:center; margin-bottom:20px;"><img src="{image_url}" alt="{judul}" style="max-width:100%; height:auto; border-radius:8px;" loading="lazy"></div>' if image_url else ""
            konten_lengkap = f"""
            {img_tag}
            {ADSTERRA_CODE}
            <div class="article-body" style="line-height: 1.8;">
                {full_text_html}
                <p style="margin-top: 25px;">
                    <a href="{link}" target="_blank" rel="nofollow noopener" style="color: #0d6efd; text-decoration: none; font-weight: bold;">
                        &rarr; Read original article
                    </a>
                </p>
            </div>
            {ADSTERRA_CODE}
            """
            with DB_LOCK:
                conn = sqlite3.connect(DB_PATH, timeout=30)
                cursor = conn.cursor()
                try:
                    cursor.execute(
                        "INSERT INTO artikel (link, judul, konten, gambar, tanggal_publish, tanggal_update) VALUES (?, ?, ?, ?, ?, ?)",
                        (link, judul, konten_lengkap, image_url, tanggal, tanggal_update)
                    )
                    conn.commit()
                    baru += 1
                    if shared_links is not None:
                        shared_links.add(link)
                    if shared_titles is not None:
                        shared_titles.append(judul)
                    if shared_hashes is not None and content_hash:
                        shared_hashes.add(content_hash)
                except sqlite3.IntegrityError:
                    duplikat += 1
                except Exception:
                    pass
                finally:
                    conn.close()
    except Exception:
        pass
    return baru, duplikat


def generate_standalone_article_pages(rows, related_index=None):
    artikel_path_dir = os.path.join(OUTPUT_DIR, ARTIKEL_DIR)
    os.makedirs(artikel_path_dir, exist_ok=True)
    generated_urls = []
    if related_index is None:
        related_index = build_related_index(rows)

    fresh_widget_html = generate_fresh_links_widget(rows, limit=12, is_inside_subdir=True)
    for idx_row, item in enumerate(rows):
        artikel_id, judul, konten, gambar, tanggal_publish, tanggal_update, link = item
        slug_filename = create_slug(judul, artikel_id)
        file_path = os.path.join(artikel_path_dir, slug_filename)
        abs_url = get_article_abs_url(judul, artikel_id)
        generated_urls.append(abs_url)

        safe_title = str(judul).replace('"', '&quot;')
        soup_desc = BeautifulSoup(konten, 'html.parser')
        clean_desc = re.sub(r'\s+', ' ', soup_desc.get_text(" ", strip=True))[:155].replace('"', '&quot;')
        meta_keywords_tag = generate_meta_keywords_tag(judul)
        img_thumb = validate_image_url(gambar)
        category = detect_category(judul)
        sentiment = detect_sentiment(judul)
        source_name = extract_source_domain(link)
        read_mins, word_count, sentence_count = calculate_read_time(konten)
        depth_tier = get_depth_tier(word_count)
        difficulty_badge = estimate_reading_difficulty(word_count, sentence_count)
        tldr_box = generate_tldr(konten)
        konten_with_toc = generate_table_of_contents(konten, artikel_id, is_standalone=True)
        related_box = get_related_articles_links(
            artikel_id, judul, rows, limit=4, is_inside_subdir=True, related_index=related_index
        )
        prev_next_nav = build_prev_next_navigation_html(idx_row, rows, is_inside_subdir=True)

        try:
            tgl_pub = datetime.fromisoformat(tanggal_publish.replace('Z', '+00:00')).strftime('%d %b %Y') if tanggal_publish else '-'
        except Exception:
            tgl_pub = tanggal_publish[:10] if tanggal_publish else '-'

        article_schema = {
            "@context": "https://schema.org",
            "@type": "NewsArticle",
            "headline": judul[:110],
            "image": [img_thumb],
            "datePublished": tanggal_publish or datetime.now().isoformat(),
            "dateModified": tanggal_update or datetime.now().isoformat(),
            "author": {"@type": "Person", "name": "Global News Desk Editor"},
            "publisher": {
                "@type": "NewsMediaOrganization",
                "name": "Global News Desk",
                "logo": {"@type": "ImageObject", "url": f"{BASE_URL}/favicon.ico"}
            },
            "mainEntityOfPage": {"@type": "WebPage", "@id": abs_url}
        }

        breadcrumb_schema_tag = generate_article_breadcrumb_jsonld(judul, category, abs_url)
        faq_schema_tag = generate_faq_schema_jsonld(judul, konten)
        entity_meta_tags = generate_entity_and_topic_meta_tags(category, tanggal_publish, tanggal_update)
        konten_with_toc = build_contextual_internal_anchors(
            konten_with_toc, artikel_id, judul, rows, related_index=related_index, max_links=2
        )
        konten_with_toc = strip_excessive_ads_from_short_articles(konten_with_toc, word_count, min_words_for_two_ads=500)

        html_single = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>{safe_title}</title>
    <meta name="description" content="{clean_desc}">
    {meta_keywords_tag}
    <link rel="canonical" href="{abs_url}">
    <meta property="og:title" content="{safe_title}">
    <meta property="og:description" content="{clean_desc}">
    <meta property="og:image" content="{img_thumb}">
    <meta property="og:url" content="{abs_url}">
    <meta property="og:type" content="article">
    <script type="application/ld+json">{json.dumps(article_schema, ensure_ascii=False)}</script>
    {breadcrumb_schema_tag}
    {faq_schema_tag}
    {entity_meta_tags}
    <style>
        :root {{
            --primary: #2563eb;
            --bg-color: #f8fafc;
            --card-bg: #ffffff;
            --text-main: #1e293b;
            --text-muted: #64748b;
            --border: #e2e8f0;
            --badge-bg: #eff6ff;
            --badge-text: #1d4ed8;
        }}
        body.dark-mode {{
            --bg-color: #0f172a;
            --card-bg: #1e293b;
            --text-main: #f1f5f9;
            --text-muted: #94a3b8;
            --border: #334155;
            --badge-bg: #1e3a8a;
            --badge-text: #93c5fd;
        }}
        body {{
            font-family: 'Segoe UI', Tahoma, Geneva, Verdana, sans-serif;
            background-color: var(--bg-color);
            color: var(--text-main);
            margin: 0;
            padding: 20px;
            line-height: 1.8;
        }}
        .article-wrapper {{
            max-width: 840px;
            margin: 0 auto;
            background: var(--card-bg);
            padding: 32px;
            border-radius: 12px;
            box-shadow: 0 4px 12px rgba(0,0,0,0.06);
        }}
        .top-nav {{
            display: flex;
            justify-content: space-between;
            align-items: center;
            padding-bottom: 16px;
            margin-bottom: 20px;
            border-bottom: 1px solid var(--border);
            flex-wrap: wrap;
            gap: 10px;
        }}
        .back-link {{
            text-decoration: none;
            color: var(--primary);
            font-weight: 700;
            font-size: 14px;
        }}
        .cat-badge {{
            background: var(--badge-bg);
            color: var(--badge-text);
            font-size: 12px;
            font-weight: 700;
            padding: 4px 10px;
            border-radius: 6px;
            text-decoration: none;
        }}
        h1 {{
            font-size: 28px;
            line-height: 1.35;
            margin: 10px 0 14px 0;
        }}
        .meta-line {{
            font-size: 13px;
            color: var(--text-muted);
            margin-bottom: 20px;
        }}
        .ctrl-btn {{
            background: var(--bg-color);
            color: var(--text-main);
            border: 1px solid var(--border);
            padding: 6px 12px;
            border-radius: 8px;
            cursor: pointer;
            font-size: 12px;
            font-weight: 600;
        }}
        @media (max-width: 600px) {{
            body {{ padding: 0; }}
            .article-wrapper {{ border-radius: 0; padding: 20px; }}
            h1 {{ font-size: 22px; }}
        }}
    </style>
</head>
<body>
    <div class="article-wrapper">
        <div class="top-nav">
            <a href="../index.html" class="back-link">&larr; Back to Portal Home</a>
            <div style="display:flex; gap:8px; align-items:center; flex-wrap:wrap;">
                <a href="../{get_category_filename(category)}" class="cat-badge">{category}</a>
                <span class="cat-badge" style="background:#fef3c7; color:#d97706;">{sentiment}</span>
                <button class="ctrl-btn" onclick="document.body.classList.toggle('dark-mode')">🌙 Dark Mode</button>
            </div>
        </div>
        <h1>{judul}</h1>
        <div class="meta-line">🌐 Source: <strong>{source_name}</strong> &bull; 📅 {tgl_pub} &bull; ⏱️ {read_mins} min read ({word_count} words, {depth_tier}, {difficulty_badge})</div>
        <div style="display:flex; gap:8px; flex-wrap:wrap; margin-bottom:18px;">
            <a href="https://api.whatsapp.com/send?text={safe_title}%20{abs_url}" target="_blank" rel="noopener" style="background:#25d366; color:#fff; padding:6px 12px; border-radius:6px; font-size:12px; font-weight:700; text-decoration:none;">💬 WhatsApp</a>
            <a href="https://twitter.com/intent/tweet?text={safe_title}&url={abs_url}" target="_blank" rel="noopener" style="background:#0f172a; color:#fff; padding:6px 12px; border-radius:6px; font-size:12px; font-weight:700; text-decoration:none;">✖ Share on X</a>
            <button class="ctrl-btn" onclick="navigator.clipboard.writeText(window.location.href).then(() => {{ this.innerText='✅ Copied!'; setTimeout(() => this.innerText='🔗 Copy Link', 1800); }})">🔗 Copy Link</button>
        </div>
        {tldr_box}
        {konten_with_toc}
        {prev_next_nav}
        {related_box}
        {fresh_widget_html}
        <footer style="margin-top:28px; padding-top:16px; border-top:1px solid var(--border); font-size:13px; color:var(--text-muted); display:flex; flex-wrap:wrap; gap:14px; justify-content:space-between;">
            <span>&copy; Global News Desk</span>
            <span style="display:flex; gap:14px; flex-wrap:wrap;">
                <a href="../index.html" style="color:var(--primary); text-decoration:none;">Home</a>
                <a href="../about.html" style="color:var(--primary); text-decoration:none;">About</a>
                <a href="../editorial-policy.html" style="color:var(--primary); text-decoration:none;">Editorial Policy</a>
                <a href="../sitemap.html" style="color:var(--primary); text-decoration:none;">Sitemap</a>
                <a href="../feed.xml" style="color:var(--primary); text-decoration:none;">RSS</a>
            </span>
        </footer>
    </div>
    <script>
        (function() {{
            const saved = localStorage.getItem('themeMode');
            if (saved === 'dark' || saved === 'oled' || (!saved && new Date().getHours() >= 18)) {{
                document.body.classList.add('dark-mode');
            }}
            const btn = document.querySelector('.top-nav .ctrl-btn');
            if (btn) {{
                btn.onclick = function() {{
                    document.body.classList.toggle('dark-mode');
                    localStorage.setItem('themeMode', document.body.classList.contains('dark-mode') ? 'dark' : 'light');
                }};
            }}
        }})();
    </script>
</body>
</html>"""
        html_single = ensure_seo_index_meta_tags(html_single, abs_url)
        html_single = apply_noindex_for_thin_pages(html_single, word_count, min_words=250)
        html_single = add_image_dimensions_and_decoding(html_single)
        html_single = inject_pre_connect_hints(html_single)
        html_single = generate_security_headers_meta(html_single)
        html_single = generate_social_meta_twitter_cards(html_single, safe_title, clean_desc, img_thumb)

        with open(file_path, "w", encoding="utf-8") as f:
            f.write(html_single)

    print(f"✅ Halaman Artikel Tunggal: {len(generated_urls)} file HTML dibuat di folder /{ARTIKEL_DIR}/")
    return generated_urls


def generate_category_pages(rows):
    """Membuat halaman arsip statis per kategori untuk meningkatkan SEO & navigasi."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    grouped = defaultdict(list)
    for row in rows:
        grouped[detect_category(row[1])].append(row)

    category_urls = []
    for category, cat_rows in grouped.items():
        filename = get_category_filename(category)
        filepath = os.path.join(OUTPUT_DIR, filename)
        category_urls.append(f"{BASE_URL}/{filename}")

        cards_html = []
        for item in cat_rows[:200]:
            artikel_id, judul, _, gambar, tanggal_publish, _, link = item
            rel_url = get_article_rel_url(judul, artikel_id)
            source_name = extract_source_domain(link)
            tgl_pub = tanggal_publish[:10] if tanggal_publish else '-'
            cards_html.append(f"""
            <article style="background:var(--card-bg); border:1px solid var(--border); border-radius:10px; padding:16px;">
                <div style="font-size:12px; color:var(--text-muted); margin-bottom:6px;">🌐 {source_name} &bull; 📅 {tgl_pub}</div>
                <h2 style="margin:0; font-size:17px; line-height:1.4;"><a href="{rel_url}" style="color:var(--text-main); text-decoration:none;">#{artikel_id}. {judul}</a></h2>
            </article>""")

        html_cat = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>{category} - Portal Berita Interaktif</title>
    <meta name="description" content="Latest curated news in {category} ({len(cat_rows)} articles).">
    <link rel="canonical" href="{BASE_URL}/{filename}">
    <style>
        :root {{ --bg-color:#f8fafc; --card-bg:#ffffff; --text-main:#1e293b; --text-muted:#64748b; --border:#e2e8f0; --primary:#2563eb; }}
        body {{ font-family:'Segoe UI',sans-serif; background:var(--bg-color); color:var(--text-main); margin:0; padding:24px; }}
        .wrap {{ max-width:1050px; margin:0 auto; }}
        .grid {{ display:grid; grid-template-columns:repeat(auto-fill, minmax(300px, 1fr)); gap:16px; margin-top:20px; }}
    </style>
</head>
<body>
    <div class="wrap">
        <a href="index.html" style="color:var(--primary); font-weight:700; text-decoration:none;">&larr; Back to Home</a>
        <h1 style="margin:12px 0 4px 0;">📂 {category}</h1>
        <p style="color:var(--text-muted); margin:0;">Showing up to 200 of {len(cat_rows)} articles in this category.</p>
        <div class="grid">{''.join(cards_html)}</div>
    </div>
</body>
</html>"""
        with open(filepath, "w", encoding="utf-8") as f:
            f.write(html_cat)

    return category_urls


def generate_404_page():
    """Membuat halaman 404.html ramah pengguna untuk GitHub Pages."""
    filepath = os.path.join(OUTPUT_DIR, "404.html")
    html_404 = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>404 - Page Not Found | Portal Berita</title>
    <style>
        body {{ font-family:'Segoe UI',sans-serif; background:#0f172a; color:#f1f5f9; display:flex; align-items:center; justify-content:center; min-height:100vh; margin:0; padding:20px; text-align:center; }}
        .box {{ max-width:460px; background:#1e293b; padding:36px; border-radius:14px; box-shadow:0 10px 25px rgba(0,0,0,0.3); }}
        a {{ display:inline-block; margin-top:18px; background:#2563eb; color:#fff; padding:10px 20px; border-radius:8px; text-decoration:none; font-weight:700; }}
    </style>
</head>
<body>
    <div class="box">
        <h1 style="margin:0 0 10px 0; font-size:44px;">404</h1>
        <p style="color:#94a3b8; line-height:1.6;">The article or page you are looking for may have moved or been archived.</p>
        <a href="{BASE_URL}/index.html">Back to Home</a>
    </div>
</body>
</html>"""
    with open(filepath, "w", encoding="utf-8") as f:
        f.write(html_404)
    return filepath


def generate_sitemap_and_robots(total_baru, total_duplikat, total_pages, single_article_urls, category_urls=None):
    conn = sqlite3.connect(DB_PATH, timeout=30)
    cursor = conn.cursor()
    cursor.execute("SELECT id, judul, konten, gambar, tanggal_publish, tanggal_update, link FROM artikel ORDER BY id DESC")
    articles = cursor.fetchall()
    conn.close()

    today = datetime.now().strftime('%Y-%m-%d')
    sitemap_path = os.path.join(OUTPUT_DIR, "sitemap.xml")
    xml_parts = [
        '<?xml version="1.0" encoding="UTF-8"?>',
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">',
        f'  <url><loc>{BASE_URL}/</loc><lastmod>{today}</lastmod><changefreq>daily</changefreq><priority>1.0</priority></url>',
        f'  <url><loc>{BASE_URL}/index.html</loc><lastmod>{today}</lastmod><changefreq>daily</changefreq><priority>0.9</priority></url>',
        f'  <url><loc>{BASE_URL}/archive.html</loc><lastmod>{today}</lastmod><changefreq>daily</changefreq><priority>0.8</priority></url>',
        f'  <url><loc>{BASE_URL}/feed.xml</loc><lastmod>{today}</lastmod><changefreq>daily</changefreq><priority>0.8</priority></url>'
    ]

    for p in range(2, total_pages + 1):
        xml_parts.append(
            f'  <url><loc>{BASE_URL}/page{p}.html</loc><lastmod>{today}</lastmod><changefreq>daily</changefreq><priority>0.8</priority></url>'
        )

    for cat_url in (category_urls or []):
        xml_parts.append(
            f'  <url><loc>{cat_url}</loc><lastmod>{today}</lastmod><changefreq>daily</changefreq><priority>0.8</priority></url>'
        )

    for art_url in single_article_urls:
        xml_parts.append(
            f'  <url><loc>{art_url}</loc><lastmod>{today}</lastmod><changefreq>weekly</changefreq><priority>0.8</priority></url>'
        )

    xml_parts.append('</urlset>')

    with open(sitemap_path, "w", encoding="utf-8") as f:
        f.write("\n".join(xml_parts))

    robots_path = os.path.join(OUTPUT_DIR, "robots.txt")
    robots_content = (
        f"User-agent: *\n"
        f"Allow: /\n"
        f"Sitemap: {BASE_URL}/sitemapindex.xml\n"
        f"Sitemap: {BASE_URL}/sitemap.xml\n"
        f"Sitemap: {BASE_URL}/news-sitemap.xml\n"
        f"Sitemap: {BASE_URL}/image-sitemap.xml\n"
        f"Sitemap: {BASE_URL}/feed.xml\n"
    )
    with open(robots_path, "w", encoding="utf-8") as f:
        f.write(robots_content)

    generate_rss_feeds_per_category(articles)
    generate_json_feed(articles)
    generate_json_api_export(articles)
    build_search_index_json(articles)
    generate_humans_txt()
    write_cname_if_configured()
    export_backend_reports(total_baru, total_duplikat)
    total_urls = len(single_article_urls) + len(category_urls or []) + total_pages + 3
    print(f"✅ Sitemap XML diperbarui: Total {total_urls} URL siap diindeks GSC.")


def export_paginated_files():
    if not os.path.exists(DB_PATH):
        return 0, [], []

    conn = sqlite3.connect(DB_PATH, timeout=30)
    cursor = conn.cursor()
    cursor.execute("SELECT id, judul, konten, gambar, tanggal_publish, tanggal_update, link FROM artikel ORDER BY id DESC")
    rows = cursor.fetchall()
    conn.close()

    if not rows:
        return 0, [], []

    related_index = build_related_index(rows)
    single_article_urls = generate_standalone_article_pages(rows, related_index=related_index)
    category_urls = generate_category_pages(rows)
    generate_archive_index_page(rows)
    generate_404_page()

    total_articles = len(rows)
    total_pages = max(1, math.ceil(total_articles / ITEMS_PER_PAGE))

    all_categories = ["All", "AI & Tech", "Hardware & Chips", "EV & Auto", "Gadgets", "Business & Policy", "General"]

    cat_counts = {"All": total_articles}
    for row in rows:
        c = detect_category(row[1])
        cat_counts[c] = cat_counts.get(c, 0) + 1

    for page_idx in range(total_pages):
        page_num = page_idx + 1
        filename = "index.html" if page_num == 1 else f"page{page_num}.html"
        chunk = rows[page_idx * ITEMS_PER_PAGE : (page_idx + 1) * ITEMS_PER_PAGE]
        part_name = "Home Page (Latest Updates)" if page_num == 1 else f"Page {page_num} (News Archive)"
        next_page_file = f"page{page_num + 1}.html" if page_num < total_pages else "index.html"
        next_page_label = f"Page {page_num + 1}" if page_num < total_pages else "Home Page"

        output_file = os.path.join(OUTPUT_DIR, filename)
        page_url = f"{BASE_URL}/{filename}"
        sample_titles = ", ".join([row[1][:50] for row in chunk[:5]])
        meta_desc = f"Interactive news catalog: {sample_titles}. Daily updates with reliable information."[:160]

        schema_script = generate_news_schema(chunk, page_url)
        if page_num == 1:
            schema_script += "\n    " + generate_website_searchaction_jsonld() + "\n    " + generate_organization_jsonld()
        ticker_html = generate_breaking_ticker(chunk, limit=6)
        trending_html = extract_trending_topics(chunk, top_n=10)

        cat_buttons_html = ""
        for cat in all_categories:
            active_cls = "active" if cat == "All" else ""
            cnt = cat_counts.get(cat, 0)
            cat_buttons_html += f'<button class="cat-btn {active_cls}" onclick="filterByCategory(\'{cat}\', this)">{cat} ({cnt})</button>\n'
        cat_buttons_html += '<button class="cat-btn" id="savedTabBtn" onclick="filterByCategory(\'SAVED\', this)">🔖 Saved (<span id="savedCount">0</span>)</button>\n'
        cat_buttons_html += '<button class="cat-btn" id="historyTabBtn" onclick="filterByCategory(\'HISTORY\', this)">🕒 History</button>\n'
        cat_buttons_html += '<button class="cat-btn" id="popularTabBtn" onclick="filterByCategory(\'POPULAR\', this)">🔥 Popular</button>\n'

        pagination_links = []
        for p in range(1, total_pages + 1):
            p_file = "index.html" if p == 1 else f"page{p}.html"
            active_cls = "active" if p == page_num else ""
            pagination_links.append(f'<a href="{p_file}" class="{active_cls}">Page {p}</a>')

        html_parts = []
        html_parts.append(f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>Portal Berita Interaktif - {part_name}</title>
    <meta name="description" content="{meta_desc}">
    <link rel="manifest" href="manifest.json">
    <link rel="alternate" type="application/rss+xml" title="RSS Feed" href="feed.xml">
    {schema_script}
    <script src="https://cdnjs.cloudflare.com/ajax/libs/html2pdf.js/0.10.1/html2pdf.bundle.min.js"></script>
    <script src="https://cdnjs.cloudflare.com/ajax/libs/qrcodejs/1.0.0/qrcode.min.js"></script>
    <style>
        :root {{
            --primary: #2563eb;
            --primary-dark: #1d4ed8;
            --bg-color: #f8fafc;
            --card-bg: #ffffff;
            --text-main: #1e293b;
            --text-muted: #64748b;
            --border: #e2e8f0;
            --badge-bg: #eff6ff;
            --badge-text: #1d4ed8;
            --font-family: 'Segoe UI', Tahoma, Geneva, Verdana, sans-serif;
            --line-height: 1.8;
        }}
        body.dark-mode {{
            --bg-color: #0f172a;
            --card-bg: #1e293b;
            --text-main: #f1f5f9;
            --text-muted: #94a3b8;
            --border: #334155;
            --badge-bg: #1e3a8a;
            --badge-text: #93c5fd;
        }}
        body.sepia-mode {{
            --bg-color: #f4ecd8;
            --card-bg: #fdfbf7;
            --text-main: #5c4033;
            --text-muted: #8c6d62;
            --border: #e0d0b8;
            --badge-bg: #faebd7;
            --badge-text: #8b4513;
        }}
        body.oled-mode {{
            --bg-color: #000000;
            --card-bg: #121212;
            --text-main: #e0e0e0;
            --text-muted: #aaaaaa;
            --border: #222222;
            --badge-bg: #1f1f1f;
            --badge-text: #bb86fc;
        }}
        body.font-serif {{ --font-family: Georgia, Cambria, 'Times New Roman', Times, serif; }}
        body.font-mono {{ --font-family: Consolas, Monaco, monospace; }}
        body.spacing-relaxed .article-body {{ line-height: 2.2 !important; }}
        body.spacing-compact .article-body {{ line-height: 1.4 !important; }}

        mark {{ background-color: #fef08a; color: inherit; padding: 2px 4px; border-radius: 4px; }}
        body.dark-mode mark {{ background-color: #854d0e; color: #fef9c3; }}

        body.zen-mode .header-box, body.zen-mode .ticker-wrap, body.zen-mode .card-actions, body.zen-mode .pagination, body.zen-mode .close-modal {{
            display: none !important;
        }}
        body.zen-mode .modal-content {{
            max-width: 950px !important;
            font-size: 19px !important;
        }}
        body {{
            font-family: var(--font-family);
            background-color: var(--bg-color);
            color: var(--text-main);
            margin: 0;
            padding: 20px;
            transition: background-color 0.25s, color 0.25s;
        }}
        .container {{ max-width: 1200px; margin: 0 auto; }}
        .ticker-wrap {{ display: flex; align-items: center; background: var(--card-bg); border: 1px solid var(--border); border-radius: 10px; overflow: hidden; margin-bottom: 18px; box-shadow: 0 2px 4px rgba(0,0,0,0.04); }}
        .ticker-label {{ background: #dc2626; color: #fff; font-weight: 800; font-size: 12px; padding: 10px 14px; letter-spacing: 0.6px; flex-shrink: 0; }}
        .ticker-scroll {{ overflow: hidden; white-space: nowrap; width: 100%; padding: 8px 0; }}
        .ticker-track {{ display: inline-block; animation: tickerMove 35s linear infinite; }}
        .ticker-track:hover {{ animation-play-state: paused; }}
        .ticker-item {{ display: inline-block; margin-right: 36px; font-size: 13px; font-weight: 600; color: var(--text-main); cursor: pointer; }}
        .ticker-item:hover {{ color: var(--primary); }}
        @keyframes tickerMove {{ 0% {{ transform: translateX(0); }} 100% {{ transform: translateX(-50%); }} }}
        .header-box {{ background: var(--card-bg); padding: 30px; border-radius: 12px; box-shadow: 0 4px 6px -1px rgba(0,0,0,0.1); text-align: center; margin-bottom: 30px; position: relative; }}
        .top-controls {{ display: flex; justify-content: flex-end; gap: 8px; margin-bottom: 12px; flex-wrap: wrap; align-items: center; }}
        .ctrl-btn {{ background: var(--bg-color); color: var(--text-main); border: 1px solid var(--border); padding: 7px 12px; border-radius: 8px; cursor: pointer; font-size: 13px; font-weight: 600; }}
        .ctrl-btn:hover {{ border-color: var(--primary); }}
        .header-box h1 {{ margin: 0 0 8px 0; font-size: 28px; color: var(--text-main); }}
        .search-row {{ display: flex; gap: 10px; max-width: 650px; margin: 18px auto 0 auto; flex-wrap: wrap; align-items: center; }}
        .search-row input {{ flex: 1; min-width: 220px; padding: 12px 18px; border: 2px solid var(--border); border-radius: 8px; font-size: 15px; background: var(--bg-color); color: var(--text-main); outline: none; }}
        .search-row input:focus {{ border-color: var(--primary); }}
        .search-row select {{ padding: 12px 14px; border: 2px solid var(--border); border-radius: 8px; font-size: 14px; background: var(--bg-color); color: var(--text-main); font-weight: 600; cursor: pointer; }}
        .mic-btn {{ background: var(--primary); color: white; border: none; padding: 12px 16px; border-radius: 8px; cursor: pointer; font-weight: bold; }}
        .trending-bar {{ display: flex; flex-wrap: wrap; justify-content: center; align-items: center; gap: 6px; margin-top: 14px; }}
        .trend-tag {{ background: transparent; border: 1px dashed var(--border); color: var(--text-muted); padding: 4px 10px; border-radius: 14px; font-size: 12px; font-weight: 600; cursor: pointer; }}
        .trend-tag:hover {{ color: var(--primary); border-color: var(--primary); }}
        .category-bar {{ display: flex; flex-wrap: wrap; justify-content: center; gap: 8px; margin-top: 16px; }}
        .cat-btn {{ background: var(--bg-color); color: var(--text-main); border: 1px solid var(--border); padding: 6px 14px; border-radius: 20px; font-size: 13px; font-weight: 600; cursor: pointer; transition: 0.2s; }}
        .cat-btn.active, .cat-btn:hover {{ background: var(--primary); color: #ffffff; border-color: var(--primary); }}
        .grid-container {{ display: grid; grid-template-columns: repeat(auto-fill, minmax(350px, 1fr)); gap: 25px; margin-bottom: 40px; }}
        .article-card {{ background: var(--card-bg); border-radius: 12px; box-shadow: 0 4px 6px -1px rgba(0,0,0,0.05); padding: 20px; display: flex; flex-direction: column; justify-content: space-between; transition: transform 0.2s, box-shadow 0.2s; position: relative; }}
        .article-card:hover {{ transform: translateY(-4px); box-shadow: 0 10px 15px -3px rgba(0,0,0,0.12); }}
        .article-card img {{ width: 100%; height: 180px; object-fit: cover; border-radius: 8px; margin-bottom: 12px; }}
        .badge-row {{ display: flex; justify-content: space-between; align-items: center; margin-bottom: 8px; gap: 6px; }}
        .cat-badge {{ display: inline-block; background: var(--badge-bg); color: var(--badge-text); font-size: 11px; font-weight: 700; padding: 4px 10px; border-radius: 6px; text-transform: uppercase; letter-spacing: 0.4px; cursor: pointer; }}
        .source-badge {{ font-size: 11px; font-weight: 700; color: var(--text-muted); background: var(--bg-color); border: 1px solid var(--border); padding: 3px 8px; border-radius: 6px; }}
        .article-card h2 {{ font-size: 18px; margin: 0 0 10px 0; color: var(--text-main); line-height: 1.4; }}
        .article-card h2 a {{ color: inherit; text-decoration: none; }}
        .article-card h2 a:hover {{ color: var(--primary); }}
        .article-meta {{ font-size: 13px; color: var(--text-muted); margin-bottom: 15px; }}
        .card-actions {{ display: flex; justify-content: space-between; align-items: center; gap: 6px; border-top: 1px solid var(--border); padding-top: 15px; margin-top: auto; flex-wrap: wrap; }}
        .btn {{ background-color: var(--primary); color: white; border: none; padding: 8px 11px; border-radius: 6px; cursor: pointer; font-size: 12px; font-weight: 600; text-decoration: none; transition: background 0.2s; }}
        .btn:hover {{ background-color: var(--primary-dark); }}
        .btn-save {{ background-color: #f59e0b; }}
        .btn-save.saved {{ background-color: #7c3aed; }}
        .btn-share {{ background-color: #10b981; }}
        .btn-pdf {{ background-color: #ef4444; }}
        .pagination {{ text-align: center; margin: 40px 0; display: flex; justify-content: center; flex-wrap: wrap; gap: 8px; }}
        .pagination a {{ display: inline-block; padding: 10px 18px; background: var(--card-bg); border-radius: 6px; text-decoration: none; color: var(--text-main); font-weight: bold; box-shadow: 0 2px 4px rgba(0,0,0,0.05); }}
        .pagination a.active {{ background: var(--primary); color: white; }}
        .modal {{ display: none; position: fixed; z-index: 1000; left: 0; top: 0; width: 100%; height: 100%; background-color: rgba(0,0,0,0.65); justify-content: center; align-items: center; padding: 20px; box-sizing: border-box; }}
        .modal-content {{ background: var(--card-bg); color: var(--text-main); width: 100%; max-width: 820px; max-height: 88vh; border-radius: 12px; padding: 0 30px 30px 30px; overflow-y: auto; position: relative; font-size: 16px; }}
        .modal-sticky-bar {{ position: sticky; top: 0; background: var(--card-bg); z-index: 20; padding: 12px 0 10px 0; border-bottom: 1px solid var(--border); margin-bottom: 16px; }}
        .progress-track {{ width: 100%; height: 4px; background: var(--border); border-radius: 4px; overflow: hidden; margin-bottom: 10px; }}
        .progress-fill {{ height: 100%; width: 0%; background: var(--primary); transition: width 0.1s; }}
        .modal-toolbar {{ display: flex; justify-content: space-between; align-items: center; flex-wrap: wrap; gap: 10px; }}
        .close-modal {{ font-size: 26px; font-weight: bold; cursor: pointer; color: var(--text-muted); line-height: 1; }}
        .social-share-bar {{ display: flex; gap: 8px; margin: 15px 0; flex-wrap: wrap; }}
        .share-pill {{ padding: 6px 12px; border-radius: 6px; font-size: 12px; font-weight: 700; color: #fff; text-decoration: none; cursor: pointer; border: none; }}
        .back-to-top {{ position: fixed; bottom: 24px; right: 24px; background: var(--primary); color: #fff; border: none; width: 44px; height: 44px; border-radius: 50%; font-size: 18px; font-weight: bold; cursor: pointer; box-shadow: 0 4px 12px rgba(0,0,0,0.2); display: none; z-index: 900; }}
        #floatingNotePopup {{ display: none; position: absolute; z-index: 1500; background: #1e293b; color: #fff; padding: 6px 12px; border-radius: 6px; font-size: 12px; cursor: pointer; box-shadow: 0 4px 6px rgba(0,0,0,0.2); }}
    </style>
</head>
<body>
    <div id="floatingNotePopup" onclick="quickSaveHighlightToNotes()">📝 Save to Notes</div>
    <div class="container">
        {ticker_html}
        <div class="header-box">
            <div class="top-controls">
                <span id="streakBadge" style="font-size:12px; font-weight:700; color:var(--primary); background:var(--badge-bg); padding:6px 10px; border-radius:8px;">🔥 Streak: 1 Days</span>
                <button class="ctrl-btn" onclick="openAnalyticsModal()">📊 Analytics</button>
                <button class="ctrl-btn" onclick="openRandomArticle()">🎲 Surprise Me</button>
                <button class="ctrl-btn" onclick="exportHistoryJSON()">💾 Export History</button>
                <input type="color" id="customColorPicker" title="Pick Custom Theme Color" onchange="applyCustomColor(this.value)" style="width:32px; height:32px; border:none; cursor:pointer; background:none; vertical-align:middle;">
                <a href="feed.xml" target="_blank" class="ctrl-btn" style="text-decoration:none;">📡 RSS</a>
                <button class="ctrl-btn" id="themeBtn" onclick="cycleThemeMode()">🌙 Theme</button>
            </div>
            <h1>Interactive News & Article Catalog - {part_name}</h1>
            <p style="color:var(--text-muted); margin:0;">Page {page_num} of {total_pages} • Total {total_articles} articles available in the daily news directory.</p>
            <div class="search-row">
                <input type="text" id="searchInput" placeholder="Search title, keyword, or source:name..." onkeyup="filterArticles()">
                <button class="mic-btn" onclick="startVoiceSearch()" title="Search by voice">🎙️</button>
                <select id="sortOrder" onchange="sortArticles()">
                    <option value="newest">⬇️ Newest</option>
                    <option value="oldest">⬆️ Oldest</option>
                </select>
            </div>
            {trending_html}
            <div class="category-bar">
                {cat_buttons_html}
            </div>
            <div style="margin-top: 15px; display:flex; justify-content:center; gap:16px; flex-wrap:wrap;">
                <a href="{next_page_file}" style="color: var(--primary); text-decoration: none; font-weight: bold;">📄 Switch to {next_page_label} →</a>
                <a href="sitemap.html" style="color: var(--primary); text-decoration: none; font-weight: bold;">🗺️ All Articles Sitemap</a>
                <a href="archive.html" style="color: var(--primary); text-decoration: none; font-weight: bold;">🗂️ Monthly Archive</a>
            </div>
        </div>

        <div class="grid-container" id="articleGrid">""")

        for item in chunk:
            artikel_id, judul, konten, gambar, tanggal_publish, tanggal_update, link = item
            safe_title = str(judul).replace('"', '').replace("'", '').replace('/', '_').replace('\\', '_')
            rel_article_url = get_article_rel_url(judul, artikel_id)
            img_thumb = validate_image_url(gambar)
            category = detect_category(judul)
            sentiment = detect_sentiment(judul)
            source_name = extract_source_domain(link)
            read_mins, word_count, sentence_count = calculate_read_time(konten)
            depth_tier = get_depth_tier(word_count)
            difficulty_badge = estimate_reading_difficulty(word_count, sentence_count)

            try:
                tgl_pub = datetime.fromisoformat(tanggal_publish.replace('Z', '+00:00')).strftime('%d %b %Y') if tanggal_publish else '-'
            except Exception:
                tgl_pub = tanggal_publish[:10] if tanggal_publish else '-'

            html_parts.append(f"""
            <div class="article-card" id="artikel-{artikel_id}" data-id="{artikel_id}" data-url="{rel_article_url}" data-title="{judul.lower()}" data-raw-title="{safe_title}" data-category="{category}" data-sentiment="{sentiment}" data-source="{source_name.lower()}" data-source-label="{source_name}" data-date="{tgl_pub}" data-readmins="{read_mins}">
                <div>
                    <a href="{rel_article_url}" style="text-decoration:none;">
                        <img src="{img_thumb}" alt="{safe_title}" loading="lazy">
                    </a>
                    <div class="badge-row">
                        <div>
                            <span class="cat-badge" onclick="filterByCategory('{category}', null)">{category}</span>
                            <span class="cat-badge" style="background:#fef3c7; color:#d97706; margin-left:4px;">{sentiment}</span>
                        </div>
                        <span class="source-badge">🌐 {source_name}</span>
                    </div>
                    <h2><a href="{rel_article_url}">#{artikel_id}. {judul}</a></h2>
                    <div class="article-meta">📅 {tgl_pub} • ⏱️ {read_mins}m • {depth_tier} ({word_count} w, {difficulty_badge})</div>
                </div>
                <div class="card-actions">
                    <a class="btn" href="{rel_article_url}">📖 Baca</a>
                    <button class="btn" style="background:#334155;" onclick="openModal({artikel_id})">👁️ Quick</button>
                    <button class="btn btn-save" id="save-btn-{artikel_id}" onclick="toggleBookmark({artikel_id})">🔖 Save</button>
                    <button class="btn btn-share" onclick="copyShareLink('{rel_article_url}', this)">🔗 Share</button>
                    <button class="btn btn-pdf" onclick="downloadPDF({artikel_id}, '{safe_title}')">📄 PDF</button>
                </div>
            </div>""")

        html_parts.append(f"""
        </div>
        <div class="pagination">
            {''.join(pagination_links)}
        </div>
        <footer style="text-align:center; padding:24px 12px; border-top:1px solid var(--border); color:var(--text-muted); font-size:13px; display:flex; justify-content:center; gap:18px; flex-wrap:wrap;">
            <span>&copy; Global News Desk</span>
            <a href="about.html" style="color:var(--primary); text-decoration:none;">About</a>
            <a href="editorial-policy.html" style="color:var(--primary); text-decoration:none;">Editorial Policy</a>
            <a href="sitemap.html" style="color:var(--primary); text-decoration:none;">HTML Sitemap</a>
            <a href="archive.html" style="color:var(--primary); text-decoration:none;">Archive</a>
            <a href="feed.xml" style="color:var(--primary); text-decoration:none;">RSS Feed</a>
        </footer>
    </div>

    <button class="back-to-top" id="backToTopBtn" onclick="window.scrollTo({{top: 0, behavior: 'smooth'}})">↑</button>

    <div id="articleModal" class="modal">
        <div class="modal-content" id="modalContainer" onscroll="onModalScroll()">
            <div class="modal-sticky-bar">
                <div class="progress-track"><div class="progress-fill" id="readingProgressBar"></div></div>
                <div class="modal-toolbar">
                    <div style="display:flex; gap:6px; align-items:center; flex-wrap:wrap;">
                        <span style="font-size:12px; color:var(--text-muted); font-weight:600;">Font:</span>
                        <button class="ctrl-btn" style="padding:4px 8px;" onclick="changeModalFont(-1)">A-</button>
                        <button class="ctrl-btn" style="padding:4px 8px;" onclick="changeModalFont(1)">A+</button>
                        <button class="ctrl-btn" style="padding:4px 8px;" onclick="cycleFontFamily()">🔤 Style</button>
                        <button class="ctrl-btn" style="padding:4px 8px;" onclick="cycleLineSpacing()">📏 Spacing</button>
                        <button class="ctrl-btn" style="padding:4px 8px;" onclick="cycleWpmSpeed()">⚡ WPM (<span id="wpmLabel">200</span>)</button>
                        <button class="ctrl-btn" style="padding:4px 8px;" onclick="toggleZenMode()" id="zenBtn">🧘 Zen</button>
                    </div>
                    <span class="close-modal" onclick="closeModal()">&times;</span>
                </div>
            </div>
            <div id="modalBody" onmouseup="handleTextHighlight(event)"></div>
        </div>
    </div>

    <div id="analyticsModal" class="modal">
        <div class="modal-content" style="max-width: 480px; padding: 30px;">
            <h3>📊 Reading Analytics Dashboard</h3>
            <div id="analyticsContent" style="margin: 20px 0; font-size: 15px; line-height: 1.8;">
                <p><b>Total Articles Read:</b> <span id="statReadCount">0</span></p>
                <p><b>Total Saved Bookmarks:</b> <span id="statSavedCount">0</span></p>
                <p><b>Reading Streak:</b> <span id="statStreak">1</span> Days</p>
            </div>
            <button class="ctrl-btn" onclick="closeAnalyticsModal()" style="width:100%; padding: 10px;">Close</button>
        </div>
    </div>

    <script>
        let currentCategory = 'All';
        let modalFontSize = 16;
        let activeReadingId = null;
        let fontStyles = ['sans', 'serif', 'mono'];
        let currentFontIdx = 0;
        let spacingStyles = ['normal', 'relaxed', 'compact'];
        let currentSpacingIdx = 0;
        let wpmSpeeds = [150, 200, 300];
        let currentWpmIdx = 1;
        let autoScrollInterval = null;
        let selectedTextRange = null;

        function getSavedIds() {{
            try {{ return JSON.parse(localStorage.getItem('savedArticles') || '[]'); }} catch (e) {{ return []; }}
        }}
        function getHistoryIds() {{
            try {{ return JSON.parse(localStorage.getItem('readHistory') || '[]'); }} catch (e) {{ return []; }}
        }}
        function recordClick(id) {{
            let pop = JSON.parse(localStorage.getItem('popularClicks') || '{{}}');
            pop[id] = (pop[id] || 0) + 1;
            localStorage.setItem('popularClicks', JSON.stringify(pop));
        }}
        function recordHistory(id) {{
            let hist = getHistoryIds().filter(x => x !== id);
            hist.unshift(id);
            if (hist.length > 50) hist.pop();
            localStorage.setItem('readHistory', JSON.stringify(hist));
        }}
        function exportHistoryJSON() {{
            let data = {{ saved: getSavedIds(), history: getHistoryIds(), exportedAt: new Date().toISOString() }};
            let blob = new Blob([JSON.stringify(data, null, 2)], {{type: 'application/json'}});
            let url = URL.createObjectURL(blob);
            let a = document.createElement('a');
            a.href = url;
            a.download = 'reader_history_backup.json';
            a.click();
        }}
        function openAnalyticsModal() {{
            document.getElementById('statReadCount').innerText = getHistoryIds().length;
            document.getElementById('statSavedCount').innerText = getSavedIds().length;
            document.getElementById('statStreak').innerText = localStorage.getItem('readerStreak') || '1';
            document.getElementById('analyticsModal').style.display = 'flex';
        }}
        function closeAnalyticsModal() {{ document.getElementById('analyticsModal').style.display = 'none'; }}
        function applyCustomColor(color) {{
            document.documentElement.style.setProperty('--primary', color);
            localStorage.setItem('customPrimaryColor', color);
        }}
        let savedColor = localStorage.getItem('customPrimaryColor');
        if (savedColor) {{
            document.documentElement.style.setProperty('--primary', savedColor);
            let picker = document.getElementById('customColorPicker');
            if (picker) picker.value = savedColor;
        }}
        function startVoiceSearch() {{
            if (!('webkitSpeechRecognition' in window) && !('SpeechRecognition' in window)) {{
                alert('Voice search is not supported in this browser.');
                return;
            }}
            let SpeechRecognition = window.SpeechRecognition || window.webkitSpeechRecognition;
            let recognition = new SpeechRecognition();
            recognition.lang = 'en-US';
            recognition.onresult = function(event) {{
                document.getElementById('searchInput').value = event.results[0][0].transcript;
                filterArticles();
            }};
            recognition.start();
        }}
        function checkStreak() {{
            let lastVisit = localStorage.getItem('lastVisitDate');
            let streak = parseInt(localStorage.getItem('readerStreak') || '1');
            let today = new Date().toISOString().slice(0, 10);
            if (lastVisit !== today) {{
                if (lastVisit) {{
                    let diffDays = Math.ceil(Math.abs(new Date(today) - new Date(lastVisit)) / (1000 * 60 * 60 * 24));
                    if (diffDays === 1) streak += 1;
                    else if (diffDays > 1) streak = 1;
                }}
                localStorage.setItem('lastVisitDate', today);
                localStorage.setItem('readerStreak', streak);
            }}
            let badge = document.getElementById('streakBadge');
            if (badge) badge.innerText = `🔥 Streak: ${{streak}} Days`;
        }}
        function syncBookmarkUI() {{
            let saved = getSavedIds();
            document.getElementById('savedCount').innerText = saved.length;
            document.querySelectorAll('.btn-save').forEach(btn => {{
                let id = parseInt(btn.id.replace('save-btn-', ''));
                if (saved.includes(id)) {{ btn.classList.add('saved'); btn.innerText = '✅ Saved'; }}
                else {{ btn.classList.remove('saved'); btn.innerText = '🔖 Save'; }}
            }});
        }}
        function toggleBookmark(id) {{
            let saved = getSavedIds();
            saved = saved.includes(id) ? saved.filter(item => item !== id) : [...saved, id];
            localStorage.setItem('savedArticles', JSON.stringify(saved));
            syncBookmarkUI();
            if (currentCategory === 'SAVED') filterArticles();
        }}
        function savePersonalNote(id) {{ localStorage.setItem('note_' + id, document.getElementById('notes-' + id).value); }}
        function getFullArticleUrl(relUrl) {{
            return window.location.href.substring(0, window.location.href.lastIndexOf('/') + 1) + relUrl;
        }}
        function showQRCode(id, relUrl) {{
            let qrDiv = document.getElementById('qrcode-' + id);
            if (qrDiv.innerHTML !== '') {{ qrDiv.style.display = qrDiv.style.display === 'none' ? 'block' : 'none'; return; }}
            qrDiv.style.display = 'block';
            new QRCode(qrDiv, {{ text: getFullArticleUrl(relUrl), width: 140, height: 140 }});
        }}
        function handleTextHighlight(event) {{
            let selection = window.getSelection();
            let popup = document.getElementById('floatingNotePopup');
            if (!selection.isCollapsed && selection.rangeCount > 0) {{
                selectedTextRange = selection.getRangeAt(0);
                popup.style.top = (event.pageY - 40) + 'px';
                popup.style.left = event.pageX + 'px';
                popup.style.display = 'block';
            }} else {{
                popup.style.display = 'none';
            }}
        }}
        function quickSaveHighlightToNotes() {{
            if (!selectedTextRange || !activeReadingId) return;
            let span = document.createElement('mark');
            span.appendChild(selectedTextRange.extractContents());
            selectedTextRange.insertNode(span);
            let textarea = document.getElementById('notes-' + activeReadingId);
            if (textarea) {{
                textarea.value = (textarea.value ? textarea.value + '\\n- ' : '- ') + span.innerText;
                savePersonalNote(activeReadingId);
            }}
            document.getElementById('floatingNotePopup').style.display = 'none';
            window.getSelection().removeAllRanges();
        }}
        function cycleThemeMode() {{
            let current = localStorage.getItem('themeMode') || 'light';
            let next = 'light';
            document.body.classList.remove('dark-mode', 'sepia-mode', 'oled-mode');
            if (current === 'light') {{ next = 'dark'; document.body.classList.add('dark-mode'); }}
            else if (current === 'dark') {{ next = 'sepia'; document.body.classList.add('sepia-mode'); }}
            else if (current === 'sepia') {{ next = 'oled'; document.body.classList.add('oled-mode'); }}
            localStorage.setItem('themeMode', next);
            updateThemeButtonText(next);
        }}
        function updateThemeButtonText(mode) {{
            let btn = document.getElementById('themeBtn');
            if (!btn) return;
            if (mode === 'dark') btn.innerText = '🌙 Dark';
            else if (mode === 'sepia') btn.innerText = '📜 Sepia';
            else if (mode === 'oled') btn.innerText = '⬛ OLED';
            else btn.innerText = '☀️ Light';
        }}
        let savedTheme = localStorage.getItem('themeMode') || (new Date().getHours() >= 18 ? 'dark' : 'light');
        if (savedTheme === 'dark') document.body.classList.add('dark-mode');
        else if (savedTheme === 'sepia') document.body.classList.add('sepia-mode');
        else if (savedTheme === 'oled') document.body.classList.add('oled-mode');
        updateThemeButtonText(savedTheme);
        function cycleFontFamily() {{
            currentFontIdx = (currentFontIdx + 1) % fontStyles.length;
            let st = fontStyles[currentFontIdx];
            document.body.classList.remove('font-serif', 'font-mono');
            if (st === 'serif') document.body.classList.add('font-serif');
            if (st === 'mono') document.body.classList.add('font-mono');
        }}
        function cycleLineSpacing() {{
            currentSpacingIdx = (currentSpacingIdx + 1) % spacingStyles.length;
            let sp = spacingStyles[currentSpacingIdx];
            document.body.classList.remove('spacing-relaxed', 'spacing-compact');
            if (sp === 'relaxed') document.body.classList.add('spacing-relaxed');
            if (sp === 'compact') document.body.classList.add('spacing-compact');
        }}
        function cycleWpmSpeed() {{
            currentWpmIdx = (currentWpmIdx + 1) % wpmSpeeds.length;
            document.getElementById('wpmLabel').innerText = wpmSpeeds[currentWpmIdx];
            if (activeReadingId) onModalScroll();
        }}
        function toggleZenMode() {{
            document.body.classList.toggle('zen-mode');
            document.getElementById('zenBtn').innerText = document.body.classList.contains('zen-mode') ? '⚡ Exit Zen' : '🧘 Zen';
        }}
        function toggleAutoScroll(btn) {{
            if (autoScrollInterval) {{
                clearInterval(autoScrollInterval); autoScrollInterval = null;
                btn.innerText = '📜 Auto-Scroll'; btn.style.background = '#7c3aed';
            }} else {{
                btn.innerText = '⏹️ Stop Scroll'; btn.style.background = '#dc2626';
                let container = document.getElementById('modalContainer');
                autoScrollInterval = setInterval(() => {{
                    if (container.scrollTop + container.clientHeight >= container.scrollHeight) {{
                        clearInterval(autoScrollInterval); autoScrollInterval = null;
                        btn.innerText = '📜 Auto-Scroll'; btn.style.background = '#7c3aed';
                    }} else {{ container.scrollTop += 1.5; }}
                }}, 30);
            }}
        }}
        function searchTopic(keyword) {{ document.getElementById('searchInput').value = keyword; filterArticles(); }}
        function filterByCategory(category, btnElement) {{
            currentCategory = category;
            if (btnElement) {{
                document.querySelectorAll('.cat-btn').forEach(b => b.classList.remove('active'));
                btnElement.classList.add('active');
            }}
            filterArticles();
        }}
        function filterArticles() {{
            let input = document.getElementById('searchInput').value.toLowerCase();
            let saved = getSavedIds();
            let hist = getHistoryIds();
            let cards = document.getElementsByClassName('article-card');
            for (let i = 0; i < cards.length; i++) {{
                let id = parseInt(cards[i].getAttribute('data-id'));
                let title = cards[i].getAttribute('data-title');
                let cat = cards[i].getAttribute('data-category');
                let source = cards[i].getAttribute('data-source');
                let matchText = input.startsWith('source:') ? source.includes(input.replace('source:', '').trim()) : title.includes(input);
                let matchCat = true;
                if (currentCategory === 'SAVED') matchCat = saved.includes(id);
                else if (currentCategory === 'HISTORY') matchCat = hist.includes(id);
                else if (currentCategory === 'POPULAR') {{
                    let pop = JSON.parse(localStorage.getItem('popularClicks') || '{{}}');
                    matchCat = (pop[id] || 0) > 0;
                }}
                else if (currentCategory !== 'All') matchCat = (cat === currentCategory);
                cards[i].style.display = (matchText && matchCat) ? "" : "none";
            }}
        }}
        function sortArticles() {{
            let order = document.getElementById('sortOrder').value;
            let grid = document.getElementById('articleGrid');
            let cards = Array.from(grid.getElementsByClassName('article-card'));
            cards.sort((a, b) => {{
                let idA = parseInt(a.getAttribute('data-id'));
                let idB = parseInt(b.getAttribute('data-id'));
                if (currentCategory === 'POPULAR') {{
                    let pop = JSON.parse(localStorage.getItem('popularClicks') || '{{}}');
                    let pA = pop[idA] || 0, pB = pop[idB] || 0;
                    if (pA !== pB) return pB - pA;
                }}
                return order === 'newest' ? (idB - idA) : (idA - idB);
            }});
            cards.forEach(c => grid.appendChild(c));
        }}
        function openRandomArticle() {{
            let cards = Array.from(document.getElementsByClassName('article-card')).filter(c => c.style.display !== 'none');
            if (!cards.length) return;
            openModal(parseInt(cards[Math.floor(Math.random() * cards.length)].getAttribute('data-id')));
        }}
        async function fetchArticleBodyHtml(relUrl) {{
            const resp = await fetch(relUrl);
            if (!resp.ok) throw new Error('Failed to load article');
            const text = await resp.text();
            const doc = new DOMParser().parseFromString(text, 'text/html');
            const wrapper = doc.querySelector('.article-wrapper');
            if (!wrapper) return '<p>Unable to load article preview.</p>';
            wrapper.querySelectorAll('.top-nav, script, footer').forEach(el => el.remove());
            wrapper.querySelectorAll('a[href]').forEach(a => {{
                const h = a.getAttribute('href');
                if (h && !h.startsWith('http') && !h.startsWith('#') && !h.startsWith('../')) {{
                    a.setAttribute('href', 'artikel/' + h);
                }} else if (h && h.startsWith('../')) {{
                    a.setAttribute('href', h.replace('../', ''));
                }}
            }});
            return wrapper.innerHTML;
        }}
        async function openModal(id) {{
            if ('speechSynthesis' in window) window.speechSynthesis.cancel();
            let card = document.getElementById('artikel-' + id);
            if (!card) return;
            let relUrl = card.getAttribute('data-url');
            let safeTitle = card.getAttribute('data-raw-title') || '';
            let cat = card.getAttribute('data-category') || 'General';
            let sent = card.getAttribute('data-sentiment') || '';
            let src = card.getAttribute('data-source-label') || 'News Source';
            let tgl = card.getAttribute('data-date') || '-';
            let readMins = card.getAttribute('data-readmins') || '2';

            activeReadingId = id;
            recordClick(id);
            recordHistory(id);

            let modalBody = document.getElementById('modalBody');
            modalBody.innerHTML = '<p style="padding:30px; text-align:center; color:var(--text-muted);">⏳ Loading full article...</p>';
            let container = document.getElementById('modalContainer');
            container.style.fontSize = modalFontSize + 'px';
            document.getElementById('articleModal').style.display = 'flex';
            document.getElementById('readingProgressBar').style.width = '0%';

            try {{
                let fetchedHtml = await fetchArticleBodyHtml(relUrl);
                let bodyId = 'modal-article-' + id;
                modalBody.innerHTML = `
                    <div id="${{bodyId}}">
                        <div class="badge-row" style="justify-content:flex-start;">
                            <span class="cat-badge" onclick="filterByCategory('${{cat}}', null); closeModal();">${{cat}}</span>
                            <span class="cat-badge" style="background:#fef3c7; color:#d97706; margin-left:4px;">${{sent}}</span>
                            <span class="source-badge">🌐 ${{src}}</span>
                            <a href="${{relUrl}}" class="cat-badge" style="background:#10b981; color:#fff; text-decoration:none;">↗ Open Full Page</a>
                        </div>
                        <div class="social-share-bar">
                            <button class="share-pill" style="background:#25d366;" onclick="shareToSocial('whatsapp', '${{safeTitle}}', '${{relUrl}}')">💬 WhatsApp</button>
                            <button class="share-pill" style="background:#000000;" onclick="shareToSocial('twitter', '${{safeTitle}}', '${{relUrl}}')">✖ X / Twitter</button>
                            <button class="share-pill" style="background:#1877f2;" onclick="shareToSocial('facebook', '${{safeTitle}}', '${{relUrl}}')">f Facebook</button>
                            <button class="share-pill" style="background:#229ed9;" onclick="shareToSocial('telegram', '${{safeTitle}}', '${{relUrl}}')">✈ Telegram</button>
                            <button class="share-pill" style="background:#64748b;" onclick="copyFullArticleText('${{bodyId}}', this)">📋 Copy Text</button>
                            <button class="share-pill" style="background:#0f172a;" onclick="copyMarkdownText('${{safeTitle}}', '${{bodyId}}', this)">📝 Markdown</button>
                            <button class="share-pill" style="background:#0d6efd;" onclick="speakArticle('${{bodyId}}', this)">🔊 Listen</button>
                            <button class="share-pill" style="background:#475569;" onclick="printArticle('${{bodyId}}')">🖨️ Print</button>
                            <button class="share-pill" style="background:#7c3aed;" onclick="toggleAutoScroll(this)">📜 Auto-Scroll</button>
                            <button class="share-pill" style="background:#d97706;" onclick="copyCitation('${{safeTitle}}', '${{src}}', '${{tgl}}', this)">📌 Cite</button>
                            <button class="share-pill" style="background:#0284c7;" onclick="showQRCode(${{id}}, '${{relUrl}}')">📱 QR Code</button>
                        </div>
                        <div id="qrcode-${{id}}" style="display:none; text-align:center; margin:15px 0; padding:10px; background:#fff; border-radius:8px; width:fit-content; margin-left:auto; margin-right:auto;"></div>
                        <div style="margin: 15px 0; padding: 10px; background: var(--bg-color); border: 1px solid var(--border); border-radius: 8px;">
                            <textarea id="notes-${{id}}" placeholder="Write personal notes or highlight article text here..." style="width: 100%; height: 60px; background: transparent; border: none; color: var(--text-main); resize: vertical; outline: none; font-family: inherit;" oninput="savePersonalNote(${{id}})"></textarea>
                        </div>
                        <div style="display:flex; justify-content:space-between; align-items:center; margin-bottom:10px;">
                            <div id="timeRemaining-${{id}}" style="font-size:12px; font-weight:600; color:var(--primary);">⏱️ ~${{readMins}} mins left to finish</div>
                            <div id="readPct-${{id}}" style="font-size:12px; font-weight:700; color:var(--text-muted);">📖 0% read</div>
                        </div>
                        <hr style="border:0; border-top:1px solid var(--border); margin:15px 0;">
                        ${{fetchedHtml}}
                    </div>
                `;
                let savedNote = localStorage.getItem('note_' + id);
                if (savedNote) {{
                    let textarea = modalBody.querySelector('#notes-' + id);
                    if (textarea) textarea.value = savedNote;
                }}
                let savedScroll = localStorage.getItem('scrollPos_' + id);
                container.scrollTop = savedScroll ? parseInt(savedScroll) : 0;
            }} catch (e) {{
                window.location.href = relUrl;
            }}
        }}
        function closeModal() {{
            if (autoScrollInterval) {{ clearInterval(autoScrollInterval); autoScrollInterval = null; }}
            if (activeReadingId) localStorage.setItem('scrollPos_' + activeReadingId, document.getElementById('modalContainer').scrollTop);
            if ('speechSynthesis' in window) window.speechSynthesis.cancel();
            document.body.classList.remove('zen-mode');
            document.getElementById('zenBtn').innerText = '🧘 Zen';
            document.getElementById('articleModal').style.display = 'none';
        }}
        function changeModalFont(delta) {{
            modalFontSize = Math.min(22, Math.max(13, modalFontSize + delta));
            document.getElementById('modalContainer').style.fontSize = modalFontSize + 'px';
        }}
        function onModalScroll() {{
            let container = document.getElementById('modalContainer');
            let scrollTop = container.scrollTop;
            let scrollHeight = container.scrollHeight - container.clientHeight;
            let pct = scrollHeight > 0 ? Math.round((scrollTop / scrollHeight) * 100) : 0;
            document.getElementById('readingProgressBar').style.width = pct + '%';
            if (activeReadingId) {{
                let timeEl = document.getElementById('modalBody').querySelector('#timeRemaining-' + activeReadingId);
                let pctEl = document.getElementById('modalBody').querySelector('#readPct-' + activeReadingId);
                let currentWpm = wpmSpeeds[currentWpmIdx];
                if (timeEl) {{
                    let cardEl = document.getElementById('artikel-' + activeReadingId);
                    let wordsText = cardEl ? cardEl.querySelector('.article-meta').innerText : '200 w';
                    let matchW = wordsText.match(/\\((\\d+)\\s+w/);
                    let totalWords = matchW ? parseInt(matchW[1]) : 250;
                    let remainingWords = Math.max(10, Math.round(totalWords * (1 - (scrollTop / (scrollHeight || 1)))));
                    let remainingMin = Math.max(1, Math.ceil(remainingWords / currentWpm));
                    timeEl.innerText = `⏱️ ~${{remainingMin}} mins left (${{currentWpm}} WPM)`;
                }}
                if (pctEl) pctEl.innerText = `📖 ${{pct}}% read`;
            }}
        }}
        function jumpToSection(event, targetId) {{
            event.preventDefault();
            let target = document.getElementById('modalBody').querySelector('#' + targetId);
            if (target) target.scrollIntoView({{ behavior: 'smooth', block: 'start' }});
        }}
        function copyShareLink(relUrl, btn) {{
            navigator.clipboard.writeText(getFullArticleUrl(relUrl)).then(() => {{
                let orig = btn.innerText; btn.innerText = '✅ Copied!';
                setTimeout(() => {{ btn.innerText = orig; }}, 1800);
            }});
        }}
        function shareToSocial(platform, title, relUrl) {{
            let url = encodeURIComponent(getFullArticleUrl(relUrl));
            let text = encodeURIComponent(title);
            let links = {{
                whatsapp: `https://api.whatsapp.com/send?text=${{text}}%20${{url}}`,
                twitter: `https://twitter.com/intent/tweet?text=${{text}}&url=${{url}}`,
                facebook: `https://www.facebook.com/sharer/sharer.php?u=${{url}}`,
                telegram: `https://t.me/share/url?url=${{url}}&text=${{text}}`
            }};
            if (links[platform]) window.open(links[platform], '_blank');
        }}
        function copyCitation(title, source, date, btn) {{
            let citeText = `Global News Desk. (${{date.slice(-4)}}). ${{title}}. Retrieved from ${{window.location.href}}`;
            navigator.clipboard.writeText(citeText).then(() => {{
                let orig = btn.innerText; btn.innerText = '✅ Cited!';
                setTimeout(() => {{ btn.innerText = orig; }}, 1800);
            }});
        }}
        function copyFullArticleText(elementId, btn) {{
            let el = document.getElementById(elementId);
            if (!el) return;
            navigator.clipboard.writeText(el.innerText.replace(/Read original article.*/g, '').trim()).then(() => {{
                let orig = btn.innerText; btn.innerText = '✅ Text Copied!';
                setTimeout(() => {{ btn.innerText = orig; }}, 1800);
            }});
        }}
        function copyMarkdownText(title, elementId, btn) {{
            let el = document.getElementById(elementId);
            if (!el) return;
            let text = el.innerText.replace(/Read original article.*/g, '').trim();
            navigator.clipboard.writeText(`# ${{title}}\\n\\n${{text}}\\n\\n*Source: ${{window.location.href}}*`).then(() => {{
                let orig = btn.innerText; btn.innerText = '✅ Markdown!';
                setTimeout(() => {{ btn.innerText = orig; }}, 1800);
            }});
        }}
        function printArticle(elementId) {{
            let el = document.getElementById(elementId);
            if (!el) return;
            let w = window.open('', '_blank');
            w.document.write('<html><head><title>Print Article</title></head><body style="font-family:sans-serif; padding:20px; line-height:1.6;">' + el.innerHTML + '</body></html>');
            w.document.close(); w.print();
        }}
        function speakArticle(elementId, btn) {{
            if (!('speechSynthesis' in window)) {{ alert('Text-to-speech is not supported in this browser.'); return; }}
            let el = document.getElementById(elementId);
            if (!el) return;
            let text = el.innerText.replace(/Read original article.*/g, '').replace(/Quick Jump:.*/g, '').trim();
            if (window.speechSynthesis.speaking) {{ window.speechSynthesis.cancel(); btn.innerText = '🔊 Listen'; return; }}
            let utterance = new SpeechSynthesisUtterance(text);
            utterance.onend = () => {{ btn.innerText = '🔊 Listen'; }};
            window.speechSynthesis.speak(utterance);
            btn.innerText = '⏹️ Stop Audio';
        }}
        window.addEventListener('scroll', () => {{
            document.getElementById('backToTopBtn').style.display = window.scrollY > 400 ? 'block' : 'none';
        }});
        window.addEventListener('DOMContentLoaded', () => {{
            checkStreak();
            syncBookmarkUI();
            let hash = window.location.hash;
            if (hash && hash.startsWith('#artikel-')) openModal(hash.replace('#artikel-', ''));
        }});
        window.onclick = function(event) {{
            if (event.target == document.getElementById('articleModal')) closeModal();
            if (event.target == document.getElementById('analyticsModal')) closeAnalyticsModal();
        }};
        async function downloadPDF(id, filename) {{
            let card = document.getElementById('artikel-' + id);
            if (!card || typeof html2pdf === 'undefined') return;
            let relUrl = card.getAttribute('data-url');
            try {{
                let htmlStr = await fetchArticleBodyHtml(relUrl);
                let wrapper = document.createElement('div');
                wrapper.style.padding = '20px';
                wrapper.style.fontFamily = 'sans-serif';
                wrapper.innerHTML = htmlStr;
                await html2pdf().set({{
                    margin: 10, filename: filename + '.pdf',
                    image: {{ type: 'jpeg', quality: 0.98 }},
                    html2canvas: {{ scale: 2, useCORS: true }},
                    jsPDF: {{ unit: 'mm', format: 'a4', orientation: 'portrait' }}
                }}).from(wrapper).save();
            }} catch (e) {{
                alert('Unable to generate PDF for this article.');
            }}
        }}
    </script>
</body>
</html>""")

        full_page_html = "\n".join(html_parts)
        full_page_html = inject_prev_next_pagination_links(full_page_html, page_num, total_pages)
        full_page_html = defer_non_critical_scripts(full_page_html)
        full_page_html = add_image_dimensions_and_decoding(full_page_html)
        with open(output_file, "w", encoding="utf-8") as f:
            f.write(full_page_html)

        print(f"✅ Katalog Grid HTML: {output_file} ({len(chunk)} artikel) | Domain: {BASE_URL}")

    return total_pages, single_article_urls, category_urls


# --- CHECKPOINTING, BATCHING, QUALITY & SEO TOOLS ---

CHECKPOINT_FILE = "rss_checkpoint.json"


def load_checkpoint():
    """Membaca indeks RSS terakhir yang sudah diproses agar bisa lanjut tanpa ulang dari 0."""
    if os.path.exists(CHECKPOINT_FILE):
        try:
            with open(CHECKPOINT_FILE, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass
    return {"last_index": 0, "updated_at": None}


def save_checkpoint(last_index, total_feeds):
    """Menyimpan posisi indeks RSS terakhir ke file checkpoint."""
    data = {
        "last_index": last_index,
        "total_feeds": total_feeds,
        "updated_at": datetime.now().isoformat()
    }
    with open(CHECKPOINT_FILE, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2)


def get_rss_batch(rss_urls, batch_size=300):
    """Mengambil potongan (batch) RSS sesuai checkpoint agar aman dari timeout GitHub Actions."""
    total = len(rss_urls)
    if total == 0:
        return [], 0, 0
    cp = load_checkpoint()
    start_idx = int(cp.get("last_index", 0))
    if start_idx >= total:
        start_idx = 0
    end_idx = min(start_idx + batch_size, total)
    return rss_urls[start_idx:end_idx], start_idx, end_idx


def clean_and_dedupe_rss_file(file_path=RSS_FILE):
    """Membersihkan baris kosong, spasi berlebih, dan menghapus URL RSS duplikat di rss_list.txt."""
    if not os.path.exists(file_path):
        return 0
    seen = set()
    cleaned = []
    with open(file_path, "r", encoding="utf-8") as f:
        for line in f:
            url = line.strip()
            if not url or url.startswith("#"):
                continue
            if url not in seen:
                seen.add(url)
                cleaned.append(url)
    with open(file_path, "w", encoding="utf-8") as f:
        f.write("\n".join(cleaned) + ("\n" if cleaned else ""))
    return len(cleaned)


def log_dead_feed(feed_url, reason="Empty or Error"):
    """Mencatat RSS feed yang mati/error ke dead_feeds.log agar mudah dievaluasi."""
    try:
        with open("dead_feeds.log", "a", encoding="utf-8") as f:
            f.write(f"[{datetime.now().isoformat()}] {feed_url} -> {reason}\n")
    except Exception:
        pass


def extract_seo_keywords(title, max_keywords=6):
    """Mengekstrak kata kunci relevan dari judul untuk tag meta keywords artikel."""
    words = re.findall(r'\b[a-zA-Z]{4,}\b', str(title).lower())
    filtered = [w for w in words if w not in STOP_WORDS]
    unique_kw = list(dict.fromkeys(filtered))[:max_keywords]
    return ", ".join(unique_kw) if unique_kw else "news, update, technology, global"


def sanitize_html_content(raw_html):
    """Membersihkan tag berbahaya (iframe asing, script liar, form, event inline) sebelum disimpan."""
    if not raw_html:
        return ""
    soup = BeautifulSoup(raw_html, "html.parser")
    for bad in soup(["script", "style", "iframe", "object", "embed", "form"]):
        bad.decompose()
    for tag in soup.find_all(True):
        for attr in list(tag.attrs):
            if attr.lower().startswith("on"):
                del tag.attrs[attr]
    return str(soup)


def cleanup_orphan_html_files(valid_ids):
    """Menghapus file HTML statis lama di folder /artikel/ yang ID-nya sudah terhapus dari database."""
    artikel_path_dir = os.path.join(OUTPUT_DIR, ARTIKEL_DIR)
    if not os.path.exists(artikel_path_dir):
        return 0
    valid_id_set = {str(i) for i in valid_ids}
    removed = 0
    for fname in os.listdir(artikel_path_dir):
        if fname.endswith(".html"):
            match = re.search(r'-(\d+)\.html$', fname)
            if match and match.group(1) not in valid_id_set:
                try:
                    os.remove(os.path.join(artikel_path_dir, fname))
                    removed += 1
                except Exception:
                    pass
    return removed


def generate_category_stats_summary(rows):
    """Menghitung statistik distribusi artikel per kategori dan sumber domain ke category_stats.json."""
    cat_counter = Counter()
    source_counter = Counter()
    for row in rows:
        cat_counter[detect_category(row[1])] += 1
        source_counter[extract_source_domain(row[6])] += 1
    stats = {
        "generated_at": datetime.now().isoformat(),
        "total_articles": len(rows),
        "by_category": dict(cat_counter),
        "top_sources": dict(source_counter.most_common(15))
    }
    with open(os.path.join(OUTPUT_DIR, "category_stats.json"), "w", encoding="utf-8") as f:
        json.dump(stats, f, indent=2, ensure_ascii=False)
    return stats


def verify_build_health():
    """Memvalidasi apakah file hasil build utama (index.html, sitemap.xml, feed.xml, robots.txt, 404.html) valid."""
    required_files = ["index.html", "sitemap.xml", "feed.xml", "robots.txt", "404.html"]
    health = {}
    for fname in required_files:
        fpath = os.path.join(OUTPUT_DIR, fname)
        exists = os.path.exists(fpath)
        size = os.path.getsize(fpath) if exists else 0
        health[fname] = {"ok": exists and size > 100, "bytes": size}
    return health


def estimate_reading_difficulty(word_count, sentence_count=1):
    """Menghitung tingkat kesulitan baca artikel berdasarkan rata-rata kata per kalimat."""
    safe_sentences = max(1, sentence_count)
    avg_words = word_count / safe_sentences
    if avg_words <= 14:
        return "🟢 Easy"
    elif avg_words <= 22:
        return "🟡 Moderate"
    return "🔴 Dense"


def normalize_article_title(title):
    """Membersihkan spasi ganda, karakter kontrol, dan tanda baca berlebih pada judul."""
    if not title:
        return "Untitled Article"
    cleaned = re.sub(r'[\r\n\t]+', ' ', str(title))
    cleaned = re.sub(r'\s{2,}', ' ', cleaned).strip()
    return cleaned[:220]


def is_duplicate_by_title_similarity(title, existing_titles, threshold=0.85):
    """Mendeteksi judul yang hampir identik (duplikat semu) meski URL tracking parameternya berbeda."""
    norm_a = set(re.findall(r'\b[a-z0-9]{3,}\b', str(title).lower()))
    if not norm_a:
        return False
    for ex in existing_titles:
        norm_b = set(re.findall(r'\b[a-z0-9]{3,}\b', str(ex).lower()))
        if not norm_b:
            continue
        jaccard = len(norm_a & norm_b) / len(norm_a | norm_b)
        if jaccard >= threshold:
            return True
    return False


def strip_tracking_params(url):
    """Menghapus parameter pelacakan umum (utm_*, fbclid, gclid, ref) dari URL artikel."""
    if not url:
        return ""
    cleaned = re.sub(r'([?&])(utm_[a-zA-Z0-9_-]+|fbclid|gclid|ref|igshid)=[^&]*', r'\1', str(url))
    cleaned = re.sub(r'[?&]+$', '', cleaned)
    cleaned = cleaned.replace('?&', '?')
    return cleaned


def validate_image_url(img_url):
    """Memastikan URL gambar valid (http/https) dan bukan data URI atau path rusak."""
    if not img_url or not isinstance(img_url, str):
        return DEFAULT_PLACEHOLDER_IMG
    img_url = img_url.strip()
    if img_url.startswith("https://") or img_url.startswith("http://"):
        return img_url
    return DEFAULT_PLACEHOLDER_IMG


def generate_meta_keywords_tag(title):
    """Menghasilkan tag HTML <meta name="keywords"> siap pakai dari fungsi ekstraksi keyword."""
    kw_str = extract_seo_keywords(title, max_keywords=6)
    safe_kw = kw_str.replace('"', '&quot;')
    return f'<meta name="keywords" content="{safe_kw}">'


def count_database_articles(db_path=DB_PATH):
    """Menghitung jumlah baris artikel aktif secara cepat di database SQLite."""
    if not os.path.exists(db_path):
        return 0
    try:
        conn = sqlite3.connect(db_path, timeout=30)
        cur = conn.cursor()
        cur.execute("SELECT COUNT(*) FROM artikel")
        cnt = cur.fetchone()[0]
        conn.close()
        return int(cnt)
    except Exception:
        return 0


def write_github_step_summary(summary_text):
    """Menulis ringkasan eksekusi ke $GITHUB_STEP_SUMMARY jika berjalan di GitHub Actions."""
    summary_path = os.environ.get("GITHUB_STEP_SUMMARY")
    if not summary_path:
        return False
    try:
        with open(summary_path, "a", encoding="utf-8") as f:
            f.write(summary_text + "\n")
        return True
    except Exception:
        return False


def get_checkpoint_progress_percent(rss_urls):
    """Menghitung persentase progres antrean RSS berdasarkan file checkpoint saat ini."""
    total = len(rss_urls)
    if total == 0:
        return 100.0
    cp = load_checkpoint()
    idx = min(max(0, int(cp.get("last_index", 0))), total)
    return round((idx / total) * 100, 2)


def reset_checkpoint_if_completed(total_feeds):
    """Mereset checkpoint ke 0 jika indeks terakhir sudah mencapai atau melebihi total RSS."""
    cp = load_checkpoint()
    if total_feeds > 0 and int(cp.get("last_index", 0)) >= total_feeds:
        save_checkpoint(0, total_feeds)
        return True
    return False


def ping_indexnow(urls, indexnow_key=None):
    """Mengirim URL artikel terbaru ke IndexNow API jika INDEXNOW_KEY tersedia."""
    key = indexnow_key or os.environ.get("INDEXNOW_KEY", "").strip()
    if not key or not urls:
        return False
    try:
        host = urlparse(BASE_URL).netloc
        payload = {
            "host": host,
            "key": key,
            "urlList": list(urls)[:1000],
        }
        resp = requests.post("https://api.indexnow.org/indexnow", json=payload, timeout=10)
        return resp.status_code in (200, 202)
    except Exception:
        return False


def escape_html_text(text):
    """1. Mengamankan karakter HTML khusus (&, <, >, kutip) untuk judul atau atribut meta."""
    return html.escape(str(text or ""), quote=True)


def compute_content_hash(text_html):
    """2. Membuat fingerprint SHA-256 isi artikel polos untuk mendeteksi konten duplikat."""
    plain = BeautifulSoup(str(text_html or ""), "html.parser").get_text(" ", strip=True).lower()
    normalized = re.sub(r'\s+', ' ', plain).strip()
    return hashlib.sha256(normalized.encode("utf-8")).hexdigest()


def filter_stale_articles(rows, max_age_days=365):
    """3. Menyaring artikel agar hanya mempertahankan artikel dalam rentang `max_age_days` hari terakhir."""
    if max_age_days <= 0:
        return list(rows)
    cutoff = datetime.now() - timedelta(days=max_age_days)
    kept = []
    for row in rows:
        raw_date = row[4] if len(row) > 4 else None
        if not raw_date:
            kept.append(row)
            continue
        try:
            dt = datetime.fromisoformat(str(raw_date).replace("Z", "+00:00")).replace(tzinfo=None)
            if dt >= cutoff:
                kept.append(row)
        except Exception:
            kept.append(row)
    return kept


def summarize_feed_domains(rss_urls, top_n=10):
    """4. Meringkas domain sumber RSS terbanyak dari daftar feed."""
    counter = Counter()
    for url in rss_urls:
        netloc = urlparse(str(url).strip()).netloc.lower()
        netloc = re.sub(r'^www\.', '', netloc)
        if netloc:
            counter[netloc] += 1
    return counter.most_common(top_n)


def prune_dead_feeds_log(log_path="dead_feeds.log", max_lines=500):
    """5. Membatasi ukuran dead_feeds.log agar hanya menyimpan `max_lines` baris terbaru."""
    if not os.path.exists(log_path):
        return 0
    try:
        with open(log_path, "r", encoding="utf-8") as f:
            lines = f.readlines()
        if len(lines) <= max_lines:
            return len(lines)
        trimmed = lines[-max_lines:]
        with open(log_path, "w", encoding="utf-8") as f:
            f.writelines(trimmed)
        return len(trimmed)
    except Exception:
        return 0


def build_search_index_json(rows, limit=1000):
    """6. Membuat api/search_index.json ringan berisi metadata pencarian cepat lintas halaman."""
    api_dir = os.path.join(OUTPUT_DIR, "api")
    os.makedirs(api_dir, exist_ok=True)
    index_items = []
    for row in list(rows)[:limit]:
        artikel_id, judul, _, _, tanggal_publish, _, link = row
        index_items.append({
            "id": artikel_id,
            "title": judul,
            "url": get_article_rel_url(judul, artikel_id),
            "category": detect_category(judul),
            "source": extract_source_domain(link),
            "published": (tanggal_publish or "")[:10],
        })
    out_path = os.path.join(api_dir, "search_index.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(index_items, f, ensure_ascii=False, separators=(",", ":"))
    return out_path


def generate_json_feed(rows, limit=30):
    """7. Membuat feed.json berstandar JSON Feed 1.1 sebagai pelengkap feed.xml."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    items = []
    for row in sorted(rows, key=lambda x: x[0], reverse=True)[:limit]:
        artikel_id, judul, konten, gambar, tanggal_publish, _, _ = row
        plain = BeautifulSoup(konten, "html.parser").get_text(" ", strip=True)
        items.append({
            "id": str(artikel_id),
            "url": get_article_abs_url(judul, artikel_id),
            "title": judul,
            "content_text": plain[:500],
            "image": validate_image_url(gambar),
            "date_published": tanggal_publish or datetime.now().isoformat(),
            "tags": [detect_category(judul)],
        })
    feed_payload = {
        "version": "https://jsonfeed.org/version/1.1",
        "title": "Portal Berita Interaktif - JSON Feed",
        "home_page_url": f"{BASE_URL}/",
        "feed_url": f"{BASE_URL}/feed.json",
        "items": items,
    }
    out_path = os.path.join(OUTPUT_DIR, "feed.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(feed_payload, f, indent=2, ensure_ascii=False)
    return out_path


def generate_archive_index_page(rows):
    """8. Membuat halaman archive.html yang mengelompokkan artikel per bulan (YYYY-MM)."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    grouped = defaultdict(list)
    for row in rows:
        raw_date = str(row[4] or "")
        month_key = raw_date[:7] if re.match(r'^\d{4}-\d{2}', raw_date) else "Undated"
        grouped[month_key].append(row)

    sections = []
    for month_key in sorted(grouped.keys(), reverse=True):
        links = []
        for row in grouped[month_key][:100]:
            aid, judul = row[0], escape_html_text(row[1])
            rel_url = get_article_rel_url(row[1], aid)
            links.append(f'<li style="margin-bottom:6px;"><a href="{rel_url}" style="color:var(--primary); text-decoration:none;">#{aid}. {judul}</a></li>')
        sections.append(f'<section style="margin-bottom:24px;"><h2>📅 {month_key} ({len(grouped[month_key])})</h2><ul style="padding-left:20px;">{"".join(links)}</ul></section>')

    html_archive = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>News Archive | Portal Berita Interaktif</title>
    <link rel="canonical" href="{BASE_URL}/archive.html">
    <style>
        :root {{ --bg-color:#f8fafc; --text-main:#1e293b; --primary:#2563eb; }}
        body {{ font-family:'Segoe UI',sans-serif; background:var(--bg-color); color:var(--text-main); max-width:900px; margin:0 auto; padding:24px; line-height:1.6; }}
    </style>
</head>
<body>
    <a href="index.html" style="color:var(--primary); font-weight:700; text-decoration:none;">&larr; Back to Home</a>
    <h1>🗂️ Monthly News Archive</h1>
    {''.join(sections) if sections else '<p>No archived articles yet.</p>'}
</body>
</html>"""
    out_path = os.path.join(OUTPUT_DIR, "archive.html")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(html_archive)
    return out_path


def generate_humans_txt():
    """9. Membuat file humans.txt standar berisi info situs dan jadwal pembaruan."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    out_path = os.path.join(OUTPUT_DIR, "humans.txt")
    content = (
        "/* TEAM */\n"
        "Site: Portal Berita Interaktif\n"
        f"URL: {BASE_URL}\n"
        "\n/* SITE */\n"
        f"Last update: {datetime.now().strftime('%Y-%m-%d')}\n"
        "Standards: HTML5, CSS3, RSS 2.0, JSON Feed 1.1\n"
        "Generator: Python RSS Static Portal Builder\n"
    )
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(content)
    return out_path


def write_cname_if_configured(custom_domain=None):
    """10. Menulis file CNAME untuk GitHub Pages jika CUSTOM_DOMAIN diset di environment."""
    domain = (custom_domain or os.environ.get("CUSTOM_DOMAIN", "")).strip()
    if not domain:
        return None
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    cname_path = os.path.join(OUTPUT_DIR, "CNAME")
    with open(cname_path, "w", encoding="utf-8") as f:
        f.write(domain + "\n")
    return cname_path



def normalize_feed_url(url):
    """1. Menormalkan URL RSS (memastikan skema http/https dan menghapus fragment #)."""
    if not url:
        return ""
    raw = str(url).strip()
    if raw.startswith("//"):
        raw = "https:" + raw
    parsed = urlparse(raw)
    if parsed.scheme.lower() not in ("http", "https") or not parsed.netloc:
        return ""
    return urlunparse((parsed.scheme.lower(), parsed.netloc.lower(), parsed.path or "/", "", parsed.query, ""))


def is_valid_http_url(url):
    """2. Memeriksa apakah URL memiliki skema http/https serta host yang valid."""
    if not url:
        return False
    parsed = urlparse(str(url).strip())
    return parsed.scheme.lower() in ("http", "https") and bool(parsed.netloc)


def resolve_relative_urls(html_content, base_url):
    """3. Mengubah tautan/gambar relatif di dalam HTML artikel menjadi URL absolut."""
    if not html_content or not base_url:
        return html_content
    try:
        soup = BeautifulSoup(html_content, "html.parser")
        for tag, attr in [("a", "href"), ("img", "src")]:
            for el in soup.find_all(tag):
                val = el.get(attr)
                if val and not val.startswith(("#", "mailto:", "javascript:", "data:")):
                    el[attr] = urljoin(base_url, val.strip())
        return str(soup)
    except Exception:
        return html_content


def extract_top_keywords_from_text(text, top_n=8):
    """4. Mengambil kata kunci frekuensi tertinggi dari teks artikel di luar STOP_WORDS."""
    words = re.findall(r"\b[a-zA-Z]{4,}\b", str(text or "").lower())
    filtered = [w for w in words if w not in STOP_WORDS]
    counts = Counter(filtered)
    return [word for word, _ in counts.most_common(top_n)]


def calculate_word_density(text, keyword):
    """5. Menghitung persentase kepadatan keyword tertentu di dalam teks artikel."""
    words = re.findall(r"\b\w+\b", str(text or "").lower())
    if not words or not keyword:
        return 0.0
    kw_tokens = re.findall(r"\b\w+\b", str(keyword).lower())
    if not kw_tokens:
        return 0.0
    if len(kw_tokens) == 1:
        matches = sum(1 for w in words if w == kw_tokens[0])
    else:
        joined = " ".join(words)
        target = " ".join(kw_tokens)
        matches = len(re.findall(r"\b" + re.escape(target) + r"\b", joined))
    return round((matches / len(words)) * 100, 2)


def is_duplicate_content_hash(content_hash, seen_hashes):
    """6. Mengecek apakah hash konten artikel sudah pernah ada pada kumpulan hash sebelumnya."""
    if not content_hash or not seen_hashes:
        return False
    return content_hash in seen_hashes


def purge_old_articles_from_db(db_path=DB_PATH, keep_latest=MAX_DB_ARTICLES):
    """7. Menghapus artikel lama di SQLite sehingga jumlah baris tetap batas maksimum."""
    if not os.path.exists(db_path):
        return 0
    try:
        conn = sqlite3.connect(db_path, timeout=30)
        cur = conn.cursor()
        cur.execute("SELECT COUNT(*) FROM artikel")
        before = cur.fetchone()[0]
        cur.execute(
            "DELETE FROM artikel WHERE id NOT IN (SELECT id FROM artikel ORDER BY id DESC LIMIT ?)",
            (int(keep_latest),),
        )
        conn.commit()
        cur.execute("SELECT COUNT(*) FROM artikel")
        after = cur.fetchone()[0]
        conn.close()
        return max(0, before - after)
    except Exception:
        return 0


def export_opml_subscriptions(rss_urls, output_path=None, max_items=5000):
    """8. Mengekspor daftar RSS aktif ke format OPML agar mudah diimpor ke RSS reader."""
    target = output_path or os.path.join(OUTPUT_DIR, "feeds.opml")
    folder = os.path.dirname(target)
    if folder:
        os.makedirs(folder, exist_ok=True)
    outlines = []
    for url in list(rss_urls)[:max_items]:
        clean_url = normalize_feed_url(url)
        if not clean_url:
            continue
        title = xml_escape(extract_source_domain(clean_url))
        esc_url = xml_escape(clean_url)
        outlines.append(f'    <outline type="rss" text="{title}" title="{title}" xmlUrl="{esc_url}"/>')
    opml_xml = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<opml version="2.0">\n'
        "  <head><title>Portal Berita RSS Feeds</title></head>\n"
        "  <body>\n"
        + "\n".join(outlines)
        + ("\n" if outlines else "")
        + "  </body>\n</opml>\n"
    )
    with open(target, "w", encoding="utf-8") as f:
        f.write(opml_xml)
    return target


def generate_sitemap_index(page_sitemaps, output_path=None):
    """9. Membuat sitemapindex.xml jika situs memiliki banyak file sitemap terpisah."""
    target = output_path or os.path.join(OUTPUT_DIR, "sitemapindex.xml")
    folder = os.path.dirname(target)
    if folder:
        os.makedirs(folder, exist_ok=True)
    today = datetime.now().strftime("%Y-%m-%d")
    entries = []
    for sm in page_sitemaps:
        loc = sm if str(sm).startswith("http") else f"{BASE_URL}/{str(sm).lstrip('/')}"
        entries.append(f"  <sitemap><loc>{xml_escape(loc)}</loc><lastmod>{today}</lastmod></sitemap>")
    xml_doc = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<sitemapindex xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        + "\n".join(entries)
        + ("\n" if entries else "")
        + "</sitemapindex>\n"
    )
    with open(target, "w", encoding="utf-8") as f:
        f.write(xml_doc)
    return target


def append_build_history_log(metrics_dict, log_path=None):
    """10. Mencatat riwayat metrik tiap proses build dalam format JSON Lines (.jsonl)."""
    target = log_path or os.path.join(OUTPUT_DIR, "build_history.jsonl")
    folder = os.path.dirname(target)
    if folder:
        os.makedirs(folder, exist_ok=True)
    record = {"timestamp": datetime.now().isoformat(), **(metrics_dict or {})}
    with open(target, "a", encoding="utf-8") as f:
        f.write(json.dumps(record, ensure_ascii=False) + "\n")
    return target



# --- 10 FAST-INDEXING & CRAWL ACCELERATION FUNCTIONS ---

def generate_google_news_sitemap(rows, hours=48):
    """1. Membuat news-sitemap.xml khusus artikel terbaru (48 jam) dengan skema Google News."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    cutoff = datetime.now() - timedelta(hours=hours)
    recent_items = []
    for row in rows:
        artikel_id, judul, _, _, tanggal_publish, _, _ = row
        pub_dt = None
        if tanggal_publish:
            try:
                pub_dt = datetime.fromisoformat(str(tanggal_publish).replace("Z", "+00:00")).replace(tzinfo=None)
            except Exception:
                pub_dt = None
        if pub_dt is None or pub_dt >= cutoff:
            pub_iso = (pub_dt or datetime.now()).strftime("%Y-%m-%dT%H:%M:%SZ")
            loc = xml_escape(get_article_abs_url(judul, artikel_id))
            title_esc = xml_escape(str(judul)[:110])
            recent_items.append(
                f"  <url>\n"
                f"    <loc>{loc}</loc>\n"
                f"    <news:news>\n"
                f"      <news:publication>\n"
                f"        <news:name>Global News Desk</news:name>\n"
                f"        <news:language>en</news:language>\n"
                f"      </news:publication>\n"
                f"      <news:publication_date>{pub_iso}</news:publication_date>\n"
                f"      <news:title>{title_esc}</news:title>\n"
                f"    </news:news>\n"
                f"  </url>"
            )
        if len(recent_items) >= 1000:
            break

    xml_out = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9" '
        'xmlns:news="http://www.google.com/schemas/sitemap-news/0.9">\n'
        + "\n".join(recent_items)
        + ("\n" if recent_items else "")
        + "</urlset>\n"
    )
    out_path = os.path.join(OUTPUT_DIR, "news-sitemap.xml")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(xml_out)
    return out_path


def generate_image_sitemap(rows, limit=2000):
    """2. Membuat image-sitemap.xml agar gambar artikel cepat terindeks di Google Images."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    entries = []
    for row in list(rows)[:limit]:
        artikel_id, judul, _, gambar, _, _, _ = row
        img_url = validate_image_url(gambar)
        if not img_url or img_url == DEFAULT_PLACEHOLDER_IMG:
            continue
        loc = xml_escape(get_article_abs_url(judul, artikel_id))
        img_loc = xml_escape(img_url)
        title_esc = xml_escape(str(judul)[:110])
        entries.append(
            f"  <url>\n"
            f"    <loc>{loc}</loc>\n"
            f"    <image:image>\n"
            f"      <image:loc>{img_loc}</image:loc>\n"
            f"      <image:title>{title_esc}</image:title>\n"
            f"    </image:image>\n"
            f"  </url>"
        )
    xml_out = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9" '
        'xmlns:image="http://www.google.com/schemas/sitemap-image/1.1">\n'
        + "\n".join(entries)
        + ("\n" if entries else "")
        + "</urlset>\n"
    )
    out_path = os.path.join(OUTPUT_DIR, "image-sitemap.xml")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(xml_out)
    return out_path


def ping_websub_hub(feed_url=None, hub_url="https://pubsubhubbub.appspot.com/"):
    """3. Mengirim sinyal push instan ke Google PubSubHubbub / WebSub saat feed diperbarui."""
    target_feed = feed_url or f"{BASE_URL}/feed.xml"
    try:
        resp = requests.post(
            hub_url,
            data={"hub.mode": "publish", "hub.url": target_feed},
            timeout=10,
        )
        return resp.status_code in (200, 202, 204)
    except Exception:
        return False


def generate_html_sitemap_page(rows, limit=1500):
    """4. Membuat sitemap.html datar agar crawler menjangkau semua artikel dalam 1 klik dari beranda."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    links_html = []
    for row in list(rows)[:limit]:
        aid, judul, _, _, tgl, _, _ = row
        rel_url = get_article_rel_url(judul, aid)
        date_str = (tgl or "")[:10]
        links_html.append(
            f'<li><span style="color:#64748b;font-size:12px;">[{escape_html_text(date_str)}]</span> '
            f'<a href="{rel_url}">#{aid}. {escape_html_text(judul)}</a></li>'
        )
    html_doc = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>HTML Sitemap - All Articles | Portal Berita Interaktif</title>
    <meta name="robots" content="index, follow">
    <link rel="canonical" href="{BASE_URL}/sitemap.html">
    <style>
        body {{ font-family:'Segoe UI',sans-serif; background:#f8fafc; color:#1e293b; max-width:980px; margin:0 auto; padding:24px; line-height:1.7; }}
        a {{ color:#2563eb; text-decoration:none; }}
        a:hover {{ text-decoration:underline; }}
        ul {{ columns: 2; column-gap: 28px; padding-left: 18px; }}
        @media (max-width: 700px) {{ ul {{ columns: 1; }} }}
    </style>
</head>
<body>
    <p><a href="index.html">&larr; Home</a> &bull; <a href="archive.html">Monthly Archive</a> &bull; <a href="sitemap.xml">XML Sitemap</a></p>
    <h1>🗺️ Complete Article Directory ({len(links_html)} Latest Links)</h1>
    <ul>{''.join(links_html)}</ul>
</body>
</html>"""
    out_path = os.path.join(OUTPUT_DIR, "sitemap.html")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(html_doc)
    return out_path


def build_prev_next_navigation_html(idx, rows, is_inside_subdir=True):
    """5. Membuat navigasi berantai Previous / Next agar bot crawler merayapi seluruh artikel tanpa dead-end."""
    prev_html = ""
    next_html = ""
    if idx > 0:
        n_id, n_title = rows[idx - 1][0], rows[idx - 1][1]
        n_href = create_slug(n_title, n_id) if is_inside_subdir else get_article_rel_url(n_title, n_id)
        next_html = f'<a href="{n_href}" style="color:var(--primary,#2563eb);text-decoration:none;font-weight:600;">&larr; Newer: #{n_id}. {escape_html_text(n_title[:55])}</a>'
    if idx + 1 < len(rows):
        p_id, p_title = rows[idx + 1][0], rows[idx + 1][1]
        p_href = create_slug(p_title, p_id) if is_inside_subdir else get_article_rel_url(p_title, p_id)
        prev_html = f'<a href="{p_href}" style="color:var(--primary,#2563eb);text-decoration:none;font-weight:600;">Older: #{p_id}. {escape_html_text(p_title[:55])} &rarr;</a>'
    if not prev_html and not next_html:
        return ""
    return f"""
    <nav aria-label="Article navigation" style="display:flex;justify-content:space-between;flex-wrap:wrap;gap:12px;margin-top:22px;padding:14px;background:var(--bg-color,#f8fafc);border:1px solid var(--border,#e2e8f0);border-radius:8px;font-size:13px;">
        <div>{next_html}</div>
        <div>{prev_html}</div>
    </nav>
    """


def generate_fresh_links_widget(rows, limit=15, is_inside_subdir=True):
    """6. Menghasilkan blok Freshly Published Posts untuk memberi internal link langsung ke artikel baru."""
    latest = list(rows)[:limit]
    if not latest:
        return ""
    items = []
    for r in latest:
        aid, judul = r[0], r[1]
        href = create_slug(judul, aid) if is_inside_subdir else get_article_rel_url(judul, aid)
        items.append(
            f'<li style="margin-bottom:5px;"><a href="{href}" style="color:var(--primary,#2563eb);text-decoration:none;">🆕 #{aid}. {escape_html_text(judul)}</a></li>'
        )
    return f"""
    <div style="margin-top:22px;padding:14px 16px;border:1px solid var(--border,#e2e8f0);border-radius:8px;font-size:13px;">
        <div style="font-weight:700;margin-bottom:8px;color:var(--text-main,#1e293b);">⚡ Freshly Published Articles</div>
        <ul style="margin:0;padding-left:18px;">{''.join(items)}</ul>
    </div>
    """


def generate_indexnow_key_file(indexnow_key=None):
    """7. Membuat file verifikasi <INDEXNOW_KEY>.txt di root situs agar ping IndexNow Bing/Yandex otomatis tervalidasi."""
    key = (indexnow_key or os.environ.get("INDEXNOW_KEY", "")).strip()
    if not key:
        return None
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    key_path = os.path.join(OUTPUT_DIR, f"{key}.txt")
    with open(key_path, "w", encoding="utf-8") as f:
        f.write(key)
    return key_path


def generate_llms_txt(rows, limit=200):
    """8. Membuat llms.txt standar di root situs untuk pengindeksan cepat oleh AI Search (Perplexity/ChatGPT/AI Overviews)."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    lines = [
        "# Portal Berita Interaktif",
        f"> Curated daily technology, hardware, EV, gadgets, and business news directory ({BASE_URL}).",
        "",
        "## Core Endpoints",
        f"- [Home Catalog]({BASE_URL}/index.html): Latest interactive news catalog",
        f"- [HTML Sitemap]({BASE_URL}/sitemap.html): Full flat directory of articles",
        f"- [XML Sitemap]({BASE_URL}/sitemapindex.xml): Master sitemap index",
        f"- [News Sitemap]({BASE_URL}/news-sitemap.xml): Last 48 hours news feed",
        f"- [RSS Feed]({BASE_URL}/feed.xml): Main RSS 2.0 syndication",
        f"- [JSON Feed]({BASE_URL}/feed.json): JSON Feed 1.1 endpoint",
        "",
        "## Latest Articles",
    ]
    for row in list(rows)[:limit]:
        aid, judul, _, _, tgl, _, _ = row
        abs_url = get_article_abs_url(judul, aid)
        date_part = f" ({tgl[:10]})" if tgl else ""
        lines.append(f"- [{judul}]({abs_url}){date_part}")

    out_path = os.path.join(OUTPUT_DIR, "llms.txt")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    return out_path


def ensure_seo_index_meta_tags(html_content, canonical_url):
    """9. Memastikan tag meta robots max-image-preview:large & canonical terpasang untuk mempercepat rich indexing."""
    if not html_content:
        return html_content
    robots_tag = '<meta name="robots" content="index, follow, max-image-preview:large, max-snippet:-1, max-video-preview:-1">'
    if 'name="robots"' not in html_content and "</head>" in html_content:
        html_content = html_content.replace("</head>", f"    {robots_tag}\n</head>", 1)
    if 'rel="canonical"' not in html_content and canonical_url and "</head>" in html_content:
        html_content = html_content.replace("</head>", f'    <link rel="canonical" href="{escape_html_text(canonical_url)}">\n</head>', 1)
    return html_content


def build_pillar_topic_hubs(rows, min_articles=5, max_hubs=25):
    """10. Membuat halaman Topic Hub (/topic-<slug>.html) untuk klaster kata kunci populer agar cepat meraih topical authority."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    kw_to_rows = defaultdict(list)
    for row in rows:
        words = set(re.findall(r'\b[a-z]{4,}\b', str(row[1]).lower()))
        for w in words:
            if w not in STOP_WORDS:
                kw_to_rows[w].append(row)

    eligible = sorted(
        [(kw, items) for kw, items in kw_to_rows.items() if len(items) >= min_articles],
        key=lambda x: len(x[1]),
        reverse=True,
    )[:max_hubs]

    hub_urls = []
    for kw, items in eligible:
        slug = re.sub(r'[^a-z0-9]+', '-', kw.lower()).strip('-')
        filename = f"topic-{slug}.html"
        filepath = os.path.join(OUTPUT_DIR, filename)
        hub_url = f"{BASE_URL}/{filename}"
        hub_urls.append(hub_url)

        list_items = []
        for r in items[:150]:
            aid, judul, _, _, tgl, _, link = r
            rel_url = get_article_rel_url(judul, aid)
            src_name = extract_source_domain(link)
            list_items.append(
                f'<li style="margin-bottom:8px;"><a href="{rel_url}" style="color:#2563eb;text-decoration:none;font-weight:600;">#{aid}. {escape_html_text(judul)}</a> '
                f'<span style="color:#64748b;font-size:12px;">({escape_html_text(src_name)} &bull; {escape_html_text((tgl or "")[:10])})</span></li>'
            )

        hub_html = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>Topic Hub: {escape_html_text(kw.title())} ({len(items)} Articles) | Portal Berita</title>
    <meta name="description" content="Complete coverage and latest news updates about {escape_html_text(kw)}.">
    <meta name="robots" content="index, follow, max-image-preview:large">
    <link rel="canonical" href="{hub_url}">
    <style>
        body {{ font-family:'Segoe UI',sans-serif; background:#f8fafc; color:#1e293b; max-width:920px; margin:0 auto; padding:24px; line-height:1.65; }}
    </style>
</head>
<body>
    <p><a href="index.html" style="color:#2563eb;font-weight:700;text-decoration:none;">&larr; Home</a> &bull; <a href="sitemap.html" style="color:#2563eb;text-decoration:none;">All Topics &amp; Links</a></p>
    <h1>🏷️ Topic Cluster: {escape_html_text(kw.title())}</h1>
    <p style="color:#64748b;">Showing {len(list_items)} curated articles covering <strong>{escape_html_text(kw)}</strong>.</p>
    <ul style="padding-left:20px;">{''.join(list_items)}</ul>
</body>
</html>"""
        with open(filepath, "w", encoding="utf-8") as f:
            f.write(hub_html)

    return hub_urls


# --- 10 FUNGSI TAMBAHAN UNTUK MEMPERCEPAT INDEXING GOOGLE ---

def is_thin_content(html_content, min_words=250):
    """1. Mendeteksi artikel terlalu pendek (<250 kata) agar tidak merusak reputasi domain."""
    plain = BeautifulSoup(str(html_content or ""), "html.parser").get_text(" ", strip=True)
    return len(plain.split()) < min_words


def apply_noindex_for_thin_pages(html_content, word_count, min_words=250):
    """2. Pasang 'noindex, follow' pada halaman tipis agar link tetap dirayapi tanpa menurunkan skor SEO."""
    if word_count >= min_words:
        return html_content
    if 'name="robots"' in html_content:
        return re.sub(
            r'<meta\s+name="robots"\s+content="[^"]*"\s*/?>',
            '<meta name="robots" content="noindex, follow">',
            html_content,
            count=1,
            flags=re.IGNORECASE,
        )
    return html_content.replace("</head>", '    <meta name="robots" content="noindex, follow">\n</head>', 1)


def inject_websub_hub_into_rss(rss_xml, feed_url=None, hub_url="https://pubsubhubbub.appspot.com/"):
    """3. Menyisipkan atom:link rel='hub' ke feed.xml agar ping WebSub Google valid secara spesifikasi."""
    target_feed = feed_url or f"{BASE_URL}/feed.xml"
    if 'xmlns:atom=' not in rss_xml:
        rss_xml = rss_xml.replace('<rss version="2.0">', '<rss version="2.0" xmlns:atom="http://www.w3.org/2005/Atom">', 1)
    hub_tags = (
        f'    <atom:link rel="hub" href="{xml_escape(hub_url)}"/>\n'
        f'    <atom:link rel="self" type="application/rss+xml" href="{xml_escape(target_feed)}"/>\n'
    )
    if 'rel="hub"' not in rss_xml and "<channel>" in rss_xml:
        rss_xml = rss_xml.replace("<channel>", f"<channel>\n{hub_tags}", 1)
    return rss_xml


def generate_article_breadcrumb_jsonld(title, category, abs_url):
    """4. Menambahkan JSON-LD BreadcrumbList khusus di setiap halaman artikel tunggal."""
    cat_url = f"{BASE_URL}/{get_category_filename(category)}"
    schema = {
        "@context": "https://schema.org",
        "@type": "BreadcrumbList",
        "itemListElement": [
            {"@type": "ListItem", "position": 1, "name": "Home", "item": f"{BASE_URL}/"},
            {"@type": "ListItem", "position": 2, "name": category, "item": cat_url},
            {"@type": "ListItem", "position": 3, "name": str(title)[:110], "item": abs_url},
        ],
    }
    return f'<script type="application/ld+json">{json.dumps(schema, ensure_ascii=False)}</script>'


def generate_faq_schema_jsonld(title, html_content):
    """5. Membuat JSON-LD FAQPage dari 2-3 kalimat kunci artikel untuk memperkaya rich result."""
    soup = BeautifulSoup(str(html_content or ""), "html.parser")
    paras = [p.get_text(" ", strip=True) for p in soup.find_all("p") if len(p.get_text(strip=True)) > 60]
    if len(paras) < 2:
        return ""
    faq_schema = {
        "@context": "https://schema.org",
        "@type": "FAQPage",
        "mainEntity": [
            {
                "@type": "Question",
                "name": f"What is the main update regarding {str(title)[:80]}?",
                "acceptedAnswer": {"@type": "Answer", "text": paras[0][:300]},
            },
            {
                "@type": "Question",
                "name": f"What are the key details about {str(title)[:80]}?",
                "acceptedAnswer": {"@type": "Answer", "text": paras[1][:300]},
            },
        ],
    }
    return f'<script type="application/ld+json">{json.dumps(faq_schema, ensure_ascii=False)}</script>'


def generate_eeat_trust_pages():
    """6. Membuat about.html & editorial-policy.html sebagai sinyal kepercayaan (E-E-A-T) untuk Google."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    pages = {
        "about.html": (
            "About Global News Desk",
            "Global News Desk curates and summarizes daily technology, hardware, EV, and business updates from reputable public sources."
        ),
        "editorial-policy.html": (
            "Editorial Policy & Corrections",
            "Every summary links back to the original publisher. Contact our editorial team for attribution updates or content corrections."
        ),
    }
    created_urls = []
    for fname, (heading, body_text) in pages.items():
        url = f"{BASE_URL}/{fname}"
        created_urls.append(url)
        doc = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>{heading} | Portal Berita Interaktif</title>
    <meta name="robots" content="index, follow">
    <link rel="canonical" href="{url}">
</head>
<body style="font-family:'Segoe UI',sans-serif;max-width:780px;margin:40px auto;padding:0 20px;line-height:1.7;">
    <a href="index.html">&larr; Back to Home</a>
    <h1>{heading}</h1>
    <p>{body_text}</p>
</body>
</html>"""
        with open(os.path.join(OUTPUT_DIR, fname), "w", encoding="utf-8") as f:
            f.write(doc)
    return created_urls


def append_extra_urls_to_sitemap(extra_urls, sitemap_filename="sitemap.xml"):
    """7. Memasukkan URL topic-*.html & halaman E-E-A-T ke sitemap.xml agar tidak terlewat."""
    sitemap_path = os.path.join(OUTPUT_DIR, sitemap_filename)
    if not extra_urls or not os.path.exists(sitemap_path):
        return 0
    with open(sitemap_path, "r", encoding="utf-8") as f:
        xml_text = f.read()
    today = datetime.now().strftime("%Y-%m-%d")
    added = []
    for u in extra_urls:
        if u and u not in xml_text:
            added.append(f'  <url><loc>{xml_escape(u)}</loc><lastmod>{today}</lastmod><changefreq>weekly</changefreq><priority>0.7</priority></url>')
    if not added:
        return 0
    xml_text = xml_text.replace("</urlset>", "\n".join(added) + "\n</urlset>", 1)
    with open(sitemap_path, "w", encoding="utf-8") as f:
        f.write(xml_text)
    return len(added)


def generate_accurate_article_lastmod(tanggal_update, tanggal_publish):
    """8. Mengambil tanggal asli artikel untuk <lastmod> sitemap (Google mengabaikan lastmod jika semua disamakan hari ini)."""
    raw = str(tanggal_update or tanggal_publish or "")
    if re.match(r"^\d{4}-\d{2}-\d{2}", raw):
        return raw[:10]
    return datetime.now().strftime("%Y-%m-%d")


def generate_firebase_headers_config(output_path="firebase_seo_headers_snippet.json"):
    """9. Membuat snippet header cache & X-Robots-Tag untuk Firebase Hosting agar crawling lebih cepat & hemat bandwidth."""
    config = {
        "hosting": {
            "cleanUrls": True,
            "trailingSlash": False,
            "headers": [
                {
                    "source": "**/*.html",
                    "headers": [
                        {"key": "Cache-Control", "value": "public, max-age=3600, must-revalidate"},
                        {"key": "X-Robots-Tag", "value": "index, follow, max-image-preview:large"}
                    ]
                },
                {
                    "source": "**/{sitemap*.xml,feed.xml,robots.txt}",
                    "headers": [{"key": "Cache-Control", "value": "public, max-age=900"}]
                }
            ]
        }
    }
    out = os.path.join(OUTPUT_DIR, output_path)
    with open(out, "w", encoding="utf-8") as f:
        json.dump(config, f, indent=2)
    return out


def ping_google_indexing_api(urls, service_account_file=None):
    """10. Mengirim URL terbaru ke Google Indexing API v3 (butuh GOOGLE_INDEXING_SA_JSON atau file service account)."""
    sa_path = service_account_file or os.environ.get("GOOGLE_INDEXING_SA_JSON", "").strip()
    if not sa_path or not os.path.exists(sa_path) or not urls:
        return 0
    try:
        from google.oauth2 import service_account
        from google.auth.transport.requests import Request as GoogleAuthRequest

        creds = service_account.Credentials.from_service_account_file(
            sa_path, scopes=["https://www.googleapis.com/auth/indexing"]
        )
        creds.refresh(GoogleAuthRequest())
        headers = {"Authorization": f"Bearer {creds.token}", "Content-Type": "application/json"}
        sent = 0
        for u in list(urls)[:100]:
            r = requests.post(
                "https://indexing.googleapis.com/v3/urlNotifications:publish",
                headers=headers,
                json={"url": u, "type": "URL_UPDATED"},
                timeout=8,
            )
            if r.status_code == 200:
                sent += 1
        return sent
    except Exception:
        return 0


# --- 10 FUNGSI TAMBAHAN CORE WEB VITALS, E-E-A-T & GOOGLE SEO ---

def defer_non_critical_scripts(html_content):
    """1. Menambahkan atribut defer pada script library eksternal berat agar tidak memblokir render awal (LCP)."""
    if not html_content:
        return html_content
    return re.sub(
        r'<script\s+src="(https://cdnjs\.cloudflare\.com/[^"]+)"(\s*)></script>',
        r'<script src="\1" defer></script>',
        html_content,
    )


def add_image_dimensions_and_decoding(html_content):
    """2. Menambahkan decoding='async' pada tag <img> untuk mengurangi blocking decode & meningkatkan skor PageSpeed."""
    if not html_content:
        return html_content
    return re.sub(
        r'<img(?![^>]*\bdecoding=)([^>]*)>',
        r'<img decoding="async"\1>',
        html_content,
    )


def generate_website_searchaction_jsonld():
    """3. Membuat JSON-LD WebSite + SearchAction di halaman utama agar Google memahami struktur pencarian situs."""
    schema = {
        "@context": "https://schema.org",
        "@type": "WebSite",
        "name": "Global News Desk - Portal Berita Interaktif",
        "url": f"{BASE_URL}/",
        "potentialAction": {
            "@type": "SearchAction",
            "target": f"{BASE_URL}/index.html?q={{search_term_string}}",
            "query-input": "required name=search_term_string",
        },
    }
    return f'<script type="application/ld+json">{json.dumps(schema, ensure_ascii=False)}</script>'


def generate_organization_jsonld():
    """4. Membuat JSON-LD NewsMediaOrganization + publishingPrinciples untuk memperkuat sinyal E-E-A-T Google."""
    schema = {
        "@context": "https://schema.org",
        "@type": "NewsMediaOrganization",
        "name": "Global News Desk",
        "url": f"{BASE_URL}/",
        "logo": f"{BASE_URL}/favicon.ico",
        "publishingPrinciples": f"{BASE_URL}/editorial-policy.html",
        "about": f"{BASE_URL}/about.html",
    }
    return f'<script type="application/ld+json">{json.dumps(schema, ensure_ascii=False)}</script>'


def inject_prev_next_pagination_links(html_content, page_num, total_pages):
    """5. Menambahkan canonical, rel=prev/next, dan noindex pada page2+ agar crawl budget fokus ke halaman artikel."""
    if not html_content or "</head>" not in html_content:
        return html_content
    curr_file = "index.html" if page_num == 1 else f"page{page_num}.html"
    tags = [f'<link rel="canonical" href="{BASE_URL}/{curr_file}">']
    if page_num > 1:
        prev_file = "index.html" if page_num == 2 else f"page{page_num - 1}.html"
        tags.append(f'<link rel="prev" href="{BASE_URL}/{prev_file}">')
        tags.append('<meta name="robots" content="noindex, follow">')
    else:
        tags.append('<meta name="robots" content="index, follow, max-image-preview:large">')
    if page_num < total_pages:
        tags.append(f'<link rel="next" href="{BASE_URL}/page{page_num + 1}.html">')
    return html_content.replace("</head>", "    " + "\n    ".join(tags) + "\n</head>", 1)


def strip_excessive_ads_from_short_articles(html_content, word_count, min_words_for_two_ads=500):
    """6. Menghapus blok iklan kedua pada artikel di bawah 500 kata agar rasio iklan vs konten tetap sehat."""
    if not html_content or word_count >= min_words_for_two_ads:
        return html_content
    marker = "upholdbrilliancerecast.com/f9e40eb3b3cd05f1038aac7b36b33ad2/invoke.js"
    if html_content.count(marker) <= 1:
        return html_content
    parts = html_content.rsplit(ADSTERRA_CODE, 1)
    return "".join(parts) if len(parts) == 2 else html_content


def generate_entity_and_topic_meta_tags(category, tanggal_publish, tanggal_update):
    """7. Menambahkan meta OpenGraph article:section & timestamp agar parser Google Discover lebih akurat."""
    pub = escape_html_text(tanggal_publish or datetime.now().isoformat())
    mod = escape_html_text(tanggal_update or tanggal_publish or datetime.now().isoformat())
    cat = escape_html_text(category or "General")
    return (
        f'<meta property="article:section" content="{cat}">\n'
        f'    <meta property="article:published_time" content="{pub}">\n'
        f'    <meta property="article:modified_time" content="{mod}">'
    )


def build_contextual_internal_anchors(html_content, current_id, current_title, all_rows, related_index=None, max_links=2):
    """8. Menyisipkan tautan internal kontekstual 'Read also' di dalam isi artikel untuk memperkuat relevansi topik."""
    if not html_content or "Read also:" in html_content:
        return html_content
    if related_index is None:
        related_index = build_related_index(all_rows)
    row_titles, row_words, inverted = related_index
    cur_words = row_words.get(current_id) or set()
    overlap = Counter()
    for w in cur_words:
        for cid in inverted.get(w, ()):
            if cid != current_id:
                overlap[cid] += 1
    top_ids = [cid for cid, _ in overlap.most_common(max_links)]
    if not top_ids:
        return html_content
    links_li = "".join(
        f'<li><a href="{create_slug(row_titles[cid], cid)}" style="color:var(--primary,#2563eb);font-weight:600;text-decoration:none;">'
        f'{escape_html_text(row_titles[cid])}</a></li>'
        for cid in top_ids if cid in row_titles
    )
    box = (
        '<div style="margin:16px 0;padding:12px 16px;background:rgba(37,99,235,0.05);border-left:3px solid #2563eb;border-radius:6px;font-size:14px;">'
        f'<strong>📌 Read also:</strong><ul style="margin:6px 0 0 0;padding-left:18px;">{links_li}</ul></div>'
    )
    target = '<p style="margin-top: 25px;">'
    if target in html_content:
        return html_content.replace(target, box + "\n" + target, 1)
    return html_content + box


def validate_sitemap_urls_limit(sitemap_filename="sitemap.xml", max_urls=45000):
    """9. Memastikan jumlah URL di sitemap.xml tidak melewati batas standar Google (50.000 URL)."""
    sitemap_path = os.path.join(OUTPUT_DIR, sitemap_filename)
    if not os.path.exists(sitemap_path):
        return 0
    with open(sitemap_path, "r", encoding="utf-8") as f:
        content = f.read()
    urls = re.findall(r"<url>.*?</url>", content, flags=re.DOTALL)
    if len(urls) <= max_urls:
        return len(urls)
    trimmed = "\n".join(urls[:max_urls])
    new_xml = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        f"{trimmed}\n</urlset>\n"
    )
    with open(sitemap_path, "w", encoding="utf-8") as f:
        f.write(new_xml)
    return max_urls


def generate_security_and_ads_txt_files():
    """10. Membuat .well-known/security.txt dan ads.txt standar untuk kredibilitas teknis domain."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    well_known = os.path.join(OUTPUT_DIR, ".well-known")
    os.makedirs(well_known, exist_ok=True)
    expires = (datetime.now() + timedelta(days=365)).strftime("%Y-%m-%dT00:00:00Z")
    sec_txt = (
        f"Contact: mailto:admin@{urlparse(BASE_URL).netloc or 'example.com'}\n"
        f"Expires: {expires}\n"
        f"Canonical: {BASE_URL}/.well-known/security.txt\n"
    )
    with open(os.path.join(well_known, "security.txt"), "w", encoding="utf-8") as f:
        f.write(sec_txt)
    ads_path = os.path.join(OUTPUT_DIR, "ads.txt")
    if not os.path.exists(ads_path):
        with open(ads_path, "w", encoding="utf-8") as f:
            f.write("# Authorized Digital Sellers\n")
    return ads_path


# --- 10 FUNGSI TAMBAHAN: PERFORMA, SITEMAP ACCURACY & GITHUB PAGES ---

def load_existing_links_set(db_path=DB_PATH):
    """1. Memuat seluruh URL artikel yang sudah ada di SQLite ke set() sekali di awal agar cek duplikat O(1)."""
    if not os.path.exists(db_path):
        return set()
    try:
        conn = sqlite3.connect(db_path, timeout=30)
        cur = conn.cursor()
        cur.execute("SELECT link FROM artikel WHERE link IS NOT NULL")
        links = {row[0] for row in cur.fetchall() if row[0]}
        conn.close()
        return links
    except Exception:
        return set()


def filter_recent_feed_entries(entries, max_entries_per_feed=15):
    """2. Membatasi jumlah item yang diproses per RSS feed agar 1 feed raksasa tidak menahan thread worker."""
    return list(entries or [])[:max(1, int(max_entries_per_feed))]


def apply_shared_page_theme_and_footer(html_content):
    """3. Menambahkan dukungan Dark Mode (localStorage) & footer navigasi E-E-A-T ke halaman kategori/arsip/topik."""
    if not html_content or "</body>" not in html_content:
        return html_content
    footer_and_theme = """
    <footer style="margin-top:32px; padding-top:16px; border-top:1px solid #cbd5e1; font-size:13px; color:#64748b; display:flex; flex-wrap:wrap; gap:14px; justify-content:space-between;">
        <span>&copy; Global News Desk</span>
        <span style="display:flex; gap:14px; flex-wrap:wrap;">
            <a href="index.html" style="color:#2563eb; text-decoration:none;">Home</a>
            <a href="about.html" style="color:#2563eb; text-decoration:none;">About</a>
            <a href="editorial-policy.html" style="color:#2563eb; text-decoration:none;">Editorial Policy</a>
            <a href="sitemap.html" style="color:#2563eb; text-decoration:none;">Sitemap</a>
            <a href="feed.xml" style="color:#2563eb; text-decoration:none;">RSS</a>
        </span>
    </footer>
    <script>
        (function() {
            const saved = localStorage.getItem('themeMode');
            if (saved === 'dark' || saved === 'oled' || (!saved && new Date().getHours() >= 18)) {
                document.body.style.background = '#0f172a';
                document.body.style.color = '#f1f5f9';
            }
        })();
    </script>
</body>"""
    return html_content.replace("</body>", footer_and_theme, 1)


def generate_default_favicon_ico():
    """4. Membuat file favicon.ico 1x1 valid jika belum ada agar JSON-LD & manifest.json tidak menghasilkan 404."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    ico_path = os.path.join(OUTPUT_DIR, "favicon.ico")
    if os.path.exists(ico_path) and os.path.getsize(ico_path) > 0:
        return ico_path
    # Minimal valid 1x1 RGBA ICO binary
    ico_bytes = (
        b"\x00\x00\x01\x00\x01\x00\x01\x01\x00\x00\x01\x00\x20\x00"
        b"\x30\x00\x00\x00\x16\x00\x00\x00\x28\x00\x00\x00\x01\x00"
        b"\x00\x00\x02\x00\x00\x00\x01\x00\x20\x00\x00\x00\x00\x00"
        b"\x04\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00"
        b"\x00\x00\x00\x00\x00\x00\xeb\x63\x25\xff\x00\x00\x00\x00"
    )
    with open(ico_path, "wb") as f:
        f.write(ico_bytes)
    return ico_path


def generate_nojekyll_and_cache_headers():
    """5. Membuat .nojekyll (agar GitHub Pages melayani .well-known/ & build lebih cepat) dan _headers standar."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    nojekyll_path = os.path.join(OUTPUT_DIR, ".nojekyll")
    if not os.path.exists(nojekyll_path):
        with open(nojekyll_path, "w", encoding="utf-8") as f:
            f.write("")
    headers_path = os.path.join(OUTPUT_DIR, "_headers")
    headers_content = (
        "/*.html\n"
        "  Cache-Control: public, max-age=3600, must-revalidate\n"
        "  X-Robots-Tag: index, follow, max-image-preview:large\n"
        "/sitemap*.xml\n"
        "  Cache-Control: public, max-age=900\n"
    )
    with open(headers_path, "w", encoding="utf-8") as f:
        f.write(headers_content)
    return nojekyll_path


def estimate_article_uniqueness_score(original_text, spun_text):
    """6. Menghitung persentase perbedaan kata antara teks sumber dan hasil parafrase (0-100%)."""
    words_a = set(re.findall(r"\b[a-z0-9]{3,}\b", str(original_text or "").lower()))
    words_b = set(re.findall(r"\b[a-z0-9]{3,}\b", str(spun_text or "").lower()))
    if not words_a or not words_b:
        return 0.0
    jaccard = len(words_a & words_b) / len(words_a | words_b)
    return round((1.0 - jaccard) * 100, 2)


def build_rss_entry_summary_fallback_guard(html_content):
    """7. Membersihkan paragraf boilerplate newsletter/cookie/iklan sisa scraping sebelum disimpan."""
    if not html_content:
        return ""
    spam_markers = (
        "subscribe to our newsletter",
        "sign up for our",
        "accept all cookies",
        "advertisement",
        "continue reading below",
        "read more:",
    )
    soup = BeautifulSoup(str(html_content), "html.parser")
    for p in soup.find_all("p"):
        txt_lower = p.get_text(" ", strip=True).lower()
        if any(m in txt_lower for m in spam_markers) and len(txt_lower) < 180:
            p.decompose()
    return str(soup)


def generate_atom_feed(rows, limit=30):
    """8. Membuat atom.xml berstandar Atom 1.0 sebagai pelengkap feed.xml dan feed.json."""
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    now_iso = datetime.now().strftime("%Y-%m-%dT%H:%M:%SZ")
    entries = []
    for row in sorted(rows, key=lambda x: x[0], reverse=True)[:limit]:
        aid, judul, konten, _, tgl_pub, tgl_upd, _ = row
        abs_url = xml_escape(get_article_abs_url(judul, aid))
        summary = xml_escape(BeautifulSoup(konten, "html.parser").get_text(" ", strip=True)[:280])
        upd_iso = f"{str(tgl_upd or tgl_pub or now_iso)[:19]}Z" if re.match(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}", str(tgl_upd or tgl_pub or "")) else now_iso
        entries.append(
            f"  <entry>\n"
            f"    <title>{xml_escape(judul)}</title>\n"
            f"    <link href=\"{abs_url}\"/>\n"
            f"    <id>{abs_url}</id>\n"
            f"    <updated>{upd_iso}</updated>\n"
            f"    <summary>{summary}...</summary>\n"
            f"  </entry>"
        )
    atom_xml = (
        '<?xml version="1.0" encoding="utf-8"?>\n'
        '<feed xmlns="http://www.w3.org/2005/Atom">\n'
        '  <title>Global News Desk - Atom Feed</title>\n'
        f'  <link href="{xml_escape(BASE_URL)}/atom.xml" rel="self"/>\n'
        f'  <link href="{xml_escape(BASE_URL)}/"/>\n'
        f'  <updated>{now_iso}</updated>\n'
        f'  <id>{xml_escape(BASE_URL)}/</id>\n'
        + "\n".join(entries)
        + ("\n" if entries else "")
        + "</feed>\n"
    )
    out_path = os.path.join(OUTPUT_DIR, "atom.xml")
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(atom_xml)
    return out_path


def remove_noindex_urls_from_sitemap(sitemap_filename="sitemap.xml"):
    """9. Menghapus URL page2.html, page3.html, dst. (yang berstatus noindex) dari sitemap.xml agar bebas warning GSC."""
    sitemap_path = os.path.join(OUTPUT_DIR, sitemap_filename)
    if not os.path.exists(sitemap_path):
        return 0
    with open(sitemap_path, "r", encoding="utf-8") as f:
        content = f.read()
    cleaned, count = re.subn(r"\s*<url><loc>[^<]*/page\d+\.html</loc>.*?</url>", "", content)
    if count > 0:
        with open(sitemap_path, "w", encoding="utf-8") as f:
            f.write(cleaned)
    return count


def sync_lastmod_dates_in_sitemap(rows, sitemap_filename="sitemap.xml"):
    """10. Mengganti <lastmod> tiap artikel di sitemap.xml dengan tanggal asli artikel agar sinyal freshness akurat."""
    sitemap_path = os.path.join(OUTPUT_DIR, sitemap_filename)
    if not rows or not os.path.exists(sitemap_path):
        return 0
    url_to_date = {}
    for row in rows:
        aid, judul, _, _, tgl_pub, tgl_upd, _ = row
        url_to_date[get_article_abs_url(judul, aid)] = generate_accurate_article_lastmod(tgl_upd, tgl_pub)
    with open(sitemap_path, "r", encoding="utf-8") as f:
        content = f.read()

    updated_count = 0

    def _replace_lastmod(match):
        nonlocal updated_count
        loc = match.group(1)
        real_date = url_to_date.get(loc)
        if real_date:
            updated_count += 1
            return f"<url><loc>{loc}</loc><lastmod>{real_date}</lastmod>"
        return match.group(0)

    new_content = re.sub(r"<url><loc>([^<]+)</loc><lastmod>[^<]+</lastmod>", _replace_lastmod, content)
    if updated_count > 0:
        with open(sitemap_path, "w", encoding="utf-8") as f:
            f.write(new_content)
    return updated_count


# --- 10 FUNGSI TAMBAHAN: ARTIKEL PANJANG BERKUALITAS, SOCIAL SEO & REPO HEALTH ---

def has_minimum_paragraph_structure(html_content, min_paragraphs=4):
    """1. Memastikan artikel memiliki minimal N paragraf utuh agar bukan 1 blok teks padat."""
    if not html_content:
        return False
    soup = BeautifulSoup(str(html_content), "html.parser")
    valid_paras = [p for p in soup.find_all("p") if len(p.get_text(" ", strip=True)) >= 40]
    return len(valid_paras) >= int(min_paragraphs)


def filter_non_english_gibberish(html_content, min_ascii_ratio=0.80):
    """2. Menyaring teks rusak/karakter aneh dengan memastikan mayoritas karakter adalah ASCII wajar."""
    plain = BeautifulSoup(str(html_content or ""), "html.parser").get_text(" ", strip=True)
    if len(plain) < 50:
        return False
    ascii_chars = sum(1 for ch in plain if 32 <= ord(ch) <= 126)
    return (ascii_chars / len(plain)) >= min_ascii_ratio


def calculate_reading_engagement_score(word_count, paragraph_count=4, has_image=True):
    """3. Menghitung skor kelayakan konten (0-100) untuk prioritas & evaluasi kualitas artikel."""
    score = min(50, int(word_count // 15))
    score += min(30, int(paragraph_count) * 5)
    if has_image:
        score += 20
    return min(100, score)


def deduplicate_urls_preserve_order(urls):
    """4. Menghapus duplikat URL sambil mempertahankan urutan asli."""
    seen = set()
    result = []
    for u in urls or []:
        if u and u not in seen:
            seen.add(u)
            result.append(u)
    return result


def generate_social_meta_twitter_cards(html_content, safe_title, clean_desc, img_thumb):
    """5. Menambahkan meta Twitter/X Card (summary_large_image) ke halaman artikel."""
    if not html_content or 'name="twitter:card"' in html_content or "</head>" not in html_content:
        return html_content
    tags = (
        '    <meta name="twitter:card" content="summary_large_image">\n'
        f'    <meta name="twitter:title" content="{safe_title}">\n'
        f'    <meta name="twitter:description" content="{clean_desc}">\n'
        f'    <meta name="twitter:image" content="{img_thumb}">\n'
    )
    return html_content.replace("</head>", tags + "</head>", 1)


def inject_pre_connect_hints(html_content):
    """6. Menambahkan preconnect & dns-prefetch untuk mempercepat resolusi domain eksternal di browser."""
    if not html_content or 'rel="preconnect"' in html_content or "</head>" not in html_content:
        return html_content
    hints = (
        '    <link rel="preconnect" href="https://cdnjs.cloudflare.com" crossorigin>\n'
        '    <link rel="dns-prefetch" href="https://cdnjs.cloudflare.com">\n'
    )
    return html_content.replace("</head>", hints + "</head>", 1)


def generate_security_headers_meta(html_content):
    """7. Menambahkan meta referrer & X-Content-Type-Options untuk meningkatkan skor Best Practices Lighthouse."""
    if not html_content or 'name="referrer"' in html_content or "</head>" not in html_content:
        return html_content
    sec_meta = (
        '    <meta name="referrer" content="strict-origin-when-cross-origin">\n'
        '    <meta http-equiv="X-Content-Type-Options" content="nosniff">\n'
    )
    return html_content.replace("</head>", sec_meta + "</head>", 1)


def enforce_repo_total_size_budget(max_total_mb=450):
    """8. Membersihkan file sementara (.tmp/.bak) dan menghitung total ukuran output agar repo tetap aman di GitHub."""
    total_bytes = 0
    for root, dirs, files in os.walk(OUTPUT_DIR):
        if ".git" in dirs:
            dirs.remove(".git")
        for fname in files:
            fpath = os.path.join(root, fname)
            if fname.endswith((".tmp", ".bak", ".pyc")):
                try:
                    os.remove(fpath)
                    continue
                except Exception:
                    pass
            try:
                total_bytes += os.path.getsize(fpath)
            except Exception:
                pass
    total_mb = round(total_bytes / (1024 * 1024), 2)
    if total_mb > max_total_mb:
        print(f"⚠️ Peringatan ukuran repo: {total_mb} MB (di atas target {max_total_mb} MB).")
    return total_mb


def build_rss_health_summary_json(total_feeds, new_articles, duplicates, dead_log_path="dead_feeds.log"):
    """9. Menyimpan ringkasan kesehatan RSS ke rss_health.json untuk pemantauan rutin."""
    dead_count = 0
    if os.path.exists(dead_log_path):
        try:
            with open(dead_log_path, "r", encoding="utf-8") as f:
                dead_count = sum(1 for _ in f)
        except Exception:
            dead_count = 0
    payload = {
        "updated_at": datetime.now().isoformat(),
        "total_feeds": int(total_feeds),
        "new_articles": int(new_articles),
        "duplicates": int(duplicates),
        "recent_dead_feed_entries": dead_count,
    }
    out_path = os.path.join(OUTPUT_DIR, "rss_health.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
    return out_path


def purge_duplicate_articles_in_db(db_path=DB_PATH):
    """10. Menghapus duplikat judul persis (case-insensitive) yang mungkin tersimpan di SQLite."""
    if not os.path.exists(db_path):
        return 0
    try:
        conn = sqlite3.connect(db_path, timeout=30)
        cur = conn.cursor()
        cur.execute("SELECT id, LOWER(TRIM(judul)) FROM artikel ORDER BY id DESC")
        rows = cur.fetchall()
        seen = set()
        dup_ids = []
        for aid, norm_title in rows:
            if norm_title in seen:
                dup_ids.append(aid)
            else:
                seen.add(norm_title)
        if dup_ids:
            cur.executemany("DELETE FROM artikel WHERE id = ?", [(i,) for i in dup_ids])
            conn.commit()
        conn.close()
        return len(dup_ids)
    except Exception:
        return 0


def scrape_massive_rss(batch_size=DEFAULT_BATCH_SIZE):
    if not os.path.exists(RSS_FILE):
        print(f"[ERROR] File {RSS_FILE} tidak ditemukan!")
        return

    init_db()
    loaded = load_keywords(KEYWORDS_FILE)
    if isinstance(loaded, tuple) and len(loaded) == 2 and isinstance(loaded[1], int):
        (_, kw_bundle), total_kw = loaded
    else:
        kw_bundle, total_kw = None, 0

    if os.path.exists(KEYWORDS_FILE):
        print(f"[*] Keyword Filter Aktif   : {total_kw} keyword unik dari {KEYWORDS_FILE}")
    else:
        print(f"[*] Keyword Filter         : Nonaktif ({KEYWORDS_FILE} tidak ada, memproses semua artikel)")

    all_rss_urls = []
    seen_rss = set()
    with open(RSS_FILE, "r", encoding="utf-8") as f:
        for line in f:
            raw_u = line.strip()
            if not raw_u or raw_u.startswith("#"):
                continue
            norm_u = normalize_feed_url(raw_u)
            if norm_u and norm_u not in seen_rss:
                seen_rss.add(norm_u)
                all_rss_urls.append(norm_u)

    total_clean_rss = len(all_rss_urls)
    reset_checkpoint_if_completed(total_clean_rss)
    batch_urls, start_idx, end_idx = get_rss_batch(all_rss_urls, batch_size=batch_size)

    conn = sqlite3.connect(DB_PATH, timeout=30)
    cur = conn.cursor()
    cur.execute("SELECT judul, konten FROM artikel ORDER BY id DESC LIMIT 1000")
    recent_rows = cur.fetchall()
    shared_titles = [r[0] for r in recent_rows]
    shared_hashes = {compute_content_hash(r[1]) for r in recent_rows if r[1]}
    conn.close()
    shared_links = load_existing_links_set(DB_PATH)

    print(f"[*] Target Domain Otomatis : {BASE_URL}")
    print(f"[*] Total RSS Dibaca       : {total_clean_rss}")
    print(f"[*] Memproses Batch RSS    : urutan {start_idx + 1} s/d {end_idx} ({len(batch_urls)} feed)")
    print(f"[*] Batas Waktu Aman       : {MAX_RUNTIME_MINUTES} menit (cadangan build+push {SCRAPE_RESERVE_MINUTES} menit)\n")

    run_start = time.monotonic()
    scrape_budget_sec = max(60, (MAX_RUNTIME_MINUTES - SCRAPE_RESERVE_MINUTES) * 60)
    scrape_deadline = run_start + scrape_budget_sec

    total_baru = 0
    total_duplikat = 0
    processed_in_batch = 0
    timed_out_early = False
    chunk_size = 50

    with ThreadPoolExecutor(max_workers=10) as executor:
        for offset in range(0, len(batch_urls), chunk_size):
            if time.monotonic() >= scrape_deadline:
                timed_out_early = True
                print(f"\n[TIMEOUT GUARD] Batas waktu scraping tercapai ({round((time.monotonic() - run_start)/60, 1)} menit). Berhenti aman untuk generate HTML & push!")
                break
            sub_batch = batch_urls[offset : offset + chunk_size]
            futures = {
                executor.submit(process_single_feed, url, kw_bundle, shared_titles, shared_hashes, shared_links, scrape_deadline): url
                for url in sub_batch
            }
            for future in as_completed(futures):
                feed_url = futures[future]
                try:
                    b, d = future.result()
                    total_baru += b
                    total_duplikat += d
                    if b == 0 and d == 0:
                        log_dead_feed(feed_url, "0 entries parsed")
                except Exception as err:
                    log_dead_feed(feed_url, str(err))
            processed_in_batch += len(sub_batch)
            if processed_in_batch % 200 == 0:
                save_checkpoint(start_idx + processed_in_batch, total_clean_rss)

    actual_end_idx = start_idx + processed_in_batch
    save_checkpoint(actual_end_idx, total_clean_rss)
    progress_pct = get_checkpoint_progress_percent(all_rss_urls)

    print("\n" + "=" * 45)
    status_label = "BERHENTI AMAN (TIME BUDGET)" if timed_out_early else "SELESAI PEMANENAN BATCH"
    print(f"[{status_label} {start_idx + 1}-{actual_end_idx}] ({progress_pct}%)")
    print(f" - Artikel Baru  : {total_baru}")
    print(f" - Duplikat/Eksis: {total_duplikat}")
    print("=" * 45)

    purged_old = purge_old_articles_from_db(DB_PATH, keep_latest=MAX_DB_ARTICLES)
    if purged_old:
        print(f"🧹 Menghapus {purged_old} artikel lama melebihi batas {MAX_DB_ARTICLES}")

    print("\n[*] Generate Halaman Tunggal, Kategori & Katalog Paginasi (Max 200 per halaman)...")
    total_pages, single_article_urls, category_urls = export_paginated_files()

    conn = sqlite3.connect(DB_PATH, timeout=30)
    cur = conn.cursor()
    cur.execute("SELECT id, judul, konten, gambar, tanggal_publish, tanggal_update, link FROM artikel ORDER BY id DESC")
    all_rows = cur.fetchall()
    conn.close()

    removed_orphans = cleanup_orphan_html_files([r[0] for r in all_rows])
    if removed_orphans:
        print(f"🧹 Membersihkan {removed_orphans} file HTML yatim di /{ARTIKEL_DIR}/")

    stats = generate_category_stats_summary(all_rows)

    print("\n[*] Generate sitemap.xml, robots.txt, JSON API, multi-channel feeds & reports...")
    generate_sitemap_and_robots(total_baru, total_duplikat, total_pages, single_article_urls, category_urls)

    export_opml_subscriptions(all_rss_urls)
    generate_atom_feed(all_rows)
    generate_google_news_sitemap(all_rows, hours=48)
    generate_image_sitemap(all_rows)
    generate_html_sitemap_page(all_rows)
    hub_urls = build_pillar_topic_hubs(all_rows, min_articles=5, max_hubs=25)
    eeat_urls = generate_eeat_trust_pages()
    append_extra_urls_to_sitemap(hub_urls + eeat_urls)
    remove_noindex_urls_from_sitemap()
    sync_lastmod_dates_in_sitemap(all_rows)
    validate_sitemap_urls_limit()
    generate_default_favicon_ico()
    generate_nojekyll_and_cache_headers()
    generate_security_and_ads_txt_files()
    generate_firebase_headers_config()
    generate_llms_txt(all_rows)
    generate_indexnow_key_file()
    generate_sitemap_index(["sitemap.xml", "news-sitemap.xml", "image-sitemap.xml"])
    ping_websub_hub(f"{BASE_URL}/feed.xml")
    ping_indexnow(single_article_urls[:100] + hub_urls[:25])
    ping_google_indexing_api(single_article_urls[:50])
    prune_dead_feeds_log()
    build_rss_health_summary_json(total_clean_rss, total_baru, total_duplikat)
    repo_mb = enforce_repo_total_size_budget(max_total_mb=450)
    top_feed_domains = summarize_feed_domains(all_rss_urls, top_n=5)
    health = verify_build_health()
    total_db = count_database_articles(DB_PATH)
    append_build_history_log({
        "batch_start": start_idx + 1,
        "batch_end": actual_end_idx,
        "total_feeds": total_clean_rss,
        "new_articles": total_baru,
        "duplicates": total_duplikat,
        "total_db_articles": total_db,
        "repo_size_mb": repo_mb,
        "stopped_early_by_time_budget": timed_out_early,
    })
    print(f"🩺 Health Check Build: {health} | Total DB: {total_db} | Top Feeds: {top_feed_domains}")

    write_github_step_summary(
        f"## Portal Build Summary\n"
        f"- **Batch RSS**: {start_idx + 1}-{actual_end_idx} / {total_clean_rss} ({progress_pct}%)\n"
        f"- **Artikel Baru**: {total_baru}\n"
        f"- **Duplikat/Eksis**: {total_duplikat}\n"
        f"- **Total Artikel DB**: {total_db}\n"
        f"- **Kategori**: {stats.get('by_category', {})}\n"
    )

    print("\n" + "=" * 45)
    print("[SELESAI] Proses build selesai dengan sukses!")
    print("=" * 45)


if __name__ == "__main__":
    scrape_massive_rss()
