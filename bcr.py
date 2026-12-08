from contextlib import contextmanager
from datetime import datetime, timezone
import json
import os
import re
import sqlite3
import threading
import time
from urllib.parse import unquote
from flask import Flask, Response, jsonify, request, stream_with_context
import requests
import urllib3

urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)

app = Flask(__name__)


@app.after_request
def add_cors_headers(resp):
    resp.headers["Access-Control-Allow-Origin"] = "*"
    resp.headers["Access-Control-Allow-Methods"] = "GET, POST, OPTIONS"
    resp.headers["Access-Control-Allow-Headers"] = "Content-Type"
    return resp


# ====================== CẤU HÌNH ======================
BASE = os.environ.get("AUTOB_BASE_URL", "https://autobcr.com").rstrip("/")
LOGIN_URL = f"{BASE}/login"
LOBBY_URL = f"{BASE}/ae/lobby"
GETNEWRESULT_URL = f"{BASE}/baccarat/getnewresult"

USERNAME = os.environ.get("AUTOB_USERNAME", "bucumh")
PASSWORD = os.environ.get("AUTOB_PASSWORD", "123456")

CACHE_DURATION = int(os.environ.get("CACHE_DURATION", "5"))
POLL_INTERVAL = int(os.environ.get("POLL_INTERVAL", "5"))
MIN_ARCHIVE_HANDS = int(os.environ.get("MIN_ARCHIVE_HANDS", "10"))

_DEFAULT_DATA_DIR = os.environ.get("RAILWAY_VOLUME_MOUNT_PATH") or "/tmp"
RAW_DB_FILE = os.environ.get("RAW_DB_FILE", os.path.join(_DEFAULT_DATA_DIR, "bcr_raw_history.db"))

autob_session = requests.Session()
autob_session.verify = False
autob_session.headers.update({
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36",
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
    "Accept-Language": "vi-VN,vi;q=0.9,en-US;q=0.8,en;q=0.7",
})

cached_data = None
cache_timestamp = None
is_authenticated = False
data_lock = threading.Lock()
fetch_lock = threading.Lock()
db_lock = threading.Lock()

# active_shoes[table_name] = {"raw_result": str, "started_at": str, "updated_at": str}
active_shoes = {}
poller_started = False
poller_lock = threading.Lock()


def _utc_now_str() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S")


def normalize_result(results_str: str) -> str:
    """Chuẩn hóa chuỗi kết quả, chỉ giữ B/P/T."""
    return "".join(c for c in (results_str or "").upper() if c in ("B", "P", "T"))


def get_csrf_token(html: str):
    match = re.search(r'<meta\s+name="csrf-token"\s+content="([^"]+)"', html)
    return match.group(1) if match else None


# ====================== LƯU TRỮ SQLITE KHÔNG GIỚI HẠN ======================
@contextmanager
def _get_conn():
    parent = os.path.dirname(RAW_DB_FILE)
    if parent:
        os.makedirs(parent, exist_ok=True)
    conn = sqlite3.connect(RAW_DB_FILE, timeout=30)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA synchronous=NORMAL;")
    try:
        yield conn
    finally:
        conn.close()


def _init_db():
    with db_lock, _get_conn() as conn:
        conn.execute("PRAGMA journal_mode=WAL;")
        conn.execute("PRAGMA synchronous=NORMAL;")
        conn.execute("""
            CREATE TABLE IF NOT EXISTS raw_shoes (
                shoe_seq INTEGER PRIMARY KEY AUTOINCREMENT,
                table_name TEXT NOT NULL,
                started_at TEXT NOT NULL,
                ended_at TEXT NOT NULL,
                total_hands INTEGER NOT NULL,
                raw_result TEXT NOT NULL
            )
        """)
        conn.execute("CREATE INDEX IF NOT EXISTS idx_raw_shoes_table ON raw_shoes(table_name, shoe_seq DESC)")
        conn.commit()


def _insert_completed_shoe(table_name: str, shoe_state: dict):
    raw_res = shoe_state.get("raw_result", "")
    if len(raw_res) < MIN_ARCHIVE_HANDS:
        return
    ended_at = _utc_now_str()
    started_at = shoe_state.get("started_at") or ended_at
    total_hands = len(raw_res)
    with db_lock, _get_conn() as conn:
        cur = conn.execute(
            """
            INSERT INTO raw_shoes (table_name, started_at, ended_at, total_hands, raw_result)
            VALUES (?, ?, ?, ?, ?)
            """,
            (table_name, started_at, ended_at, total_hands, raw_res),
        )
        seq = cur.lastrowid
        conn.commit()
    print(f"📦 Lưu bàn #{seq} | {table_name} | {total_hands} ván", flush=True)


def _db_stats() -> tuple:
    with _get_conn() as conn:
        row = conn.execute("SELECT COUNT(*), COALESCE(SUM(total_hands), 0) FROM raw_shoes").fetchone()
        return int(row[0]), int(row[1])


def _query_shoes(table_filter=None, limit=100, offset=0) -> list:
    where = "WHERE table_name = ?" if table_filter else ""
    params = [table_filter] if table_filter else []
    sql = f"""
        SELECT shoe_seq, table_name, started_at, ended_at, total_hands, raw_result
        FROM raw_shoes
        {where}
        ORDER BY shoe_seq DESC
    """
    if limit and limit > 0:
        sql += " LIMIT ? OFFSET ?"
        params.extend([limit, max(0, offset)])
    with _get_conn() as conn:
        rows = conn.execute(sql, params).fetchall()
    return [dict(r) for r in rows]


def _sync_shoes_locked(items: list):
    """Theo dõi chuỗi raw PBPPPB... từng bàn; xào bài mới thì ghi thẳng vào DB không giới hạn."""
    now = _utc_now_str()
    for item in items:
        table_name = item["table_name"]
        curr = item["result"]
        prev_state = active_shoes.get(table_name)

        if prev_state is None:
            active_shoes[table_name] = {
                "raw_result": curr,
                "started_at": now,
                "updated_at": now,
            }
            continue

        prev_res = prev_state["raw_result"]
        if curr == prev_res:
            continue

        is_reset = len(curr) < len(prev_res) or not curr.startswith(prev_res)
        if is_reset:
            _insert_completed_shoe(table_name, prev_state)
            active_shoes[table_name] = {
                "raw_result": curr,
                "started_at": now,
                "updated_at": now,
            }
            continue

        prev_state["raw_result"] = curr
        prev_state["updated_at"] = now


# ====================== ĐĂNG NHẬP & LẤY DỮ LIỆU GỐC ======================
def login_autob():
    global is_authenticated
    try:
        autob_session.cookies.clear()
        get_resp = autob_session.get(LOGIN_URL, timeout=30)
        token = get_csrf_token(get_resp.text)

        form_data = {
            "username": USERNAME,
            "password": PASSWORD,
            "_token": token,
            "action": "Login",
        }
        headers = {
            "Referer": LOGIN_URL,
            "Origin": BASE,
            "Content-Type": "application/x-www-form-urlencoded",
        }
        login_resp = autob_session.post(LOGIN_URL, data=form_data, headers=headers, timeout=30)
        is_authenticated = login_resp.status_code == 200 and "/login" not in login_resp.url
        if not is_authenticated and login_resp.status_code == 200:
            is_authenticated = 'name="password"' not in login_resp.text
        return is_authenticated
    except Exception as e:
        is_authenticated = False
        print(f"Login error: {e}", flush=True)
        return False


def go_to_lobby_autob():
    try:
        resp = autob_session.get(LOBBY_URL, timeout=30)
        return resp.status_code == 200 and "/login" not in resp.url
    except Exception as e:
        print(f"Lobby error: {e}", flush=True)
        return False


def ensure_session(force=False):
    global is_authenticated
    if is_authenticated and not force:
        return True
    print("🔄 Đang đăng nhập lại autobcr...", flush=True)
    if not login_autob():
        print("❌ Đăng nhập thất bại!", flush=True)
        return False
    go_to_lobby_autob()
    print("✅ Đã vào lobby", flush=True)
    return True


def _request_autob_result():
    xsrf_token = ""
    xsrf_cookie = autob_session.cookies.get("XSRF-TOKEN")
    if xsrf_cookie:
        xsrf_token = unquote(xsrf_cookie)

    headers = {
        "Referer": LOBBY_URL,
        "Origin": BASE,
        "X-Requested-With": "XMLHttpRequest",
        "X-XSRF-TOKEN": xsrf_token,
        "Content-Type": "application/x-www-form-urlencoded; charset=UTF-8",
    }
    return autob_session.post(GETNEWRESULT_URL, data={"gameCode": "ae"}, headers=headers, timeout=30)


def fetch_autob_data():
    global is_authenticated
    try:
        if not ensure_session():
            return []

        resp = _request_autob_result()
        need_relogin = resp.status_code in (401, 403, 419) or "/login" in resp.url
        json_data = None

        if not need_relogin:
            try:
                json_data = resp.json()
            except ValueError:
                need_relogin = True

        if need_relogin:
            is_authenticated = False
            if not ensure_session(force=True):
                return []
            resp = _request_autob_result()
            json_data = resp.json()

        if not json_data or not json_data.get("data"):
            return []

        return [
            {
                "table_name": item.get("table_name", ""),
                "result": normalize_result(item.get("result", "")),
                "goodRoad": item.get("goodRoad", ""),
            }
            for item in json_data["data"]
        ]
    except Exception as e:
        print(f"Fetch autob error: {e}", flush=True)
        return []


def fetch_data_with_cache(force=False):
    global cached_data, cache_timestamp

    if not force:
        with data_lock:
            if cache_timestamp and (time.time() - cache_timestamp) < CACHE_DURATION:
                return cached_data

    with fetch_lock:
        if not force:
            with data_lock:
                if cache_timestamp and (time.time() - cache_timestamp) < CACHE_DURATION:
                    return cached_data

        data = fetch_autob_data()
        with data_lock:
            if not data:
                if cached_data:
                    print("⚠️ Không có dữ liệu mới, dùng cache cũ", flush=True)
                    return cached_data
                return None

            _sync_shoes_locked(data)
            cached_data = data
            cache_timestamp = time.time()
            return cached_data


def _poll_loop():
    while True:
        try:
            fetch_data_with_cache(force=True)
        except Exception as e:
            print(f"Poller error: {e}", flush=True)
        time.sleep(POLL_INTERVAL)


def start_poller():
    global poller_started
    with poller_lock:
        if poller_started:
            return
        _init_db()
        t = threading.Thread(target=_poll_loop, daemon=True, name="autobcr-poller")
        t.start()
        poller_started = True
        print(f"🚀 Đã bật collector nền ({POLL_INTERVAL}s/lần) -> {RAW_DB_FILE}", flush=True)


# ====================== API THU THẬP DỮ LIỆU THÔ ======================
@app.route("/", methods=["GET"])
@app.route("/health", methods=["GET"])
def health_check():
    _init_db()
    with data_lock:
        active_count = len(active_shoes)
    shoes_count, hands_count = _db_stats()
    return jsonify({
        "status": "ok",
        "mode": "raw_collector_unlimited",
        "authenticated": is_authenticated,
        "hasCache": cached_data is not None,
        "activeTables": active_count,
        "completedShoes": shoes_count,
        "totalHandsStored": hands_count,
        "dbFile": RAW_DB_FILE,
    })


@app.route("/bcr/all", methods=["GET"])
def api_all():
    """Lấy chuỗi kết quả PBPPPB... hiện tại của tất cả các bàn đang mở."""
    data = fetch_data_with_cache()
    if data is None:
        return jsonify({"error": "Không thể tải dữ liệu"}), 500

    return jsonify({
        "success": True,
        "lastUpdate": _utc_now_str(),
        "total": len(data),
        "data": data,
    })


@app.route("/bcr/room/<room_id>", methods=["GET"])
def api_by_room(room_id):
    """Lấy chuỗi kết quả PBPPPB... hiện tại của 1 phòng."""
    data = fetch_data_with_cache()
    if data is None:
        return jsonify({"error": "Không thể tải dữ liệu"}), 500

    found = next((item for item in data if item["table_name"] == room_id), None)
    if not found:
        return jsonify({"error": f"Không tìm thấy phòng {room_id}"}), 404

    return jsonify({"success": True, "data": found})


def _parse_limit(raw_limit: str, default: int = 100) -> int:
    if raw_limit is None:
        return default
    if raw_limit.lower() in ("all", "0", "unlimited"):
        return 0
    try:
        return max(0, int(raw_limit))
    except ValueError:
        return default


@app.route("/bcr/history", methods=["GET"])
def api_history_all():
    """Lịch sử toàn bộ bàn đã thu thập (không giới hạn 500; truyền ?limit=0 hoặc ?limit=all để lấy hết)."""
    _init_db()
    table_filter = request.args.get("table")
    limit = _parse_limit(request.args.get("limit"), 100)
    offset = max(0, request.args.get("offset", default=0, type=int))

    items = _query_shoes(table_filter=table_filter, limit=limit, offset=offset)
    shoes_count, hands_count = _db_stats()
    return jsonify({
        "success": True,
        "total": len(items),
        "totalStored": shoes_count,
        "totalHandsStored": hands_count,
        "offset": offset,
        "data": items,
    })


@app.route("/bcr/history/<room_id>", methods=["GET"])
def api_history_room(room_id):
    """Lịch sử thu thập không giới hạn của riêng 1 phòng."""
    _init_db()
    limit = _parse_limit(request.args.get("limit"), 100)
    offset = max(0, request.args.get("offset", default=0, type=int))

    items = _query_shoes(table_filter=room_id, limit=limit, offset=offset)
    return jsonify({
        "success": True,
        "table_name": room_id,
        "total": len(items),
        "offset": offset,
        "data": items,
    })


@app.route("/bcr/export", methods=["GET"])
def api_export_raw():
    """Stream toàn bộ dữ liệu đã thu thập không giới hạn (?format=jsonl|txt|json, ?table=)."""
    _init_db()
    fmt = (request.args.get("format") or "jsonl").lower()
    table_filter = request.args.get("table")

    def generate():
        last_seq = 0
        where = "WHERE table_name = ? AND shoe_seq > ?" if table_filter else "WHERE shoe_seq > ?"
        batch_sql = f"""
            SELECT shoe_seq, table_name, started_at, ended_at, total_hands, raw_result
            FROM raw_shoes
            {where}
            ORDER BY shoe_seq ASC
            LIMIT 1000
        """
        first = True
        if fmt == "json":
            yield "["
        while True:
            params = [table_filter, last_seq] if table_filter else [last_seq]
            with _get_conn() as conn:
                rows = [dict(r) for r in conn.execute(batch_sql, params).fetchall()]
            if not rows:
                break
            last_seq = rows[-1]["shoe_seq"]
            if fmt == "json":
                chunks = []
                for r in rows:
                    chunks.append(("," if not first else "") + json.dumps(r, ensure_ascii=False))
                    first = False
                yield "".join(chunks)
            elif fmt == "txt":
                yield "".join(f"{r['raw_result']}\n" for r in rows)
            else:
                yield "".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rows)
        if fmt == "json":
            yield "]"

    ext = "json" if fmt == "json" else ("txt" if fmt == "txt" else "jsonl")
    mime = "application/json" if fmt == "json" else "text/plain; charset=utf-8"
    return Response(
        stream_with_context(generate()),
        mimetype=mime,
        headers={"Content-Disposition": f"attachment; filename=bcr_raw_shoes.{ext}"},
    )


@app.route("/bcr/refresh", methods=["POST"])
def refresh_cache():
    data = fetch_data_with_cache(force=True)
    if data is None:
        return jsonify({"error": "Không thể refresh dữ liệu"}), 500
    return jsonify({"message": "Cache refreshed", "total_rooms": len(data)})


# Tự bật poller nền khi chạy dưới gunicorn (trừ khi DISABLE_POLLER=1 khi test)
if os.environ.get("DISABLE_POLLER") != "1":
    start_poller()


if __name__ == "__main__":
    print("╔════════════════════════════════════════╗")
    print("║  BACCARAT COLLECTOR - UNLIMITED RAW    ║")
    print("╚════════════════════════════════════════╝")
    port = int(os.environ.get("PORT", 1111))
    app.run(host="0.0.0.0", port=port, debug=False, use_reloader=False)
