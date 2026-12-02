from flask import Flask, jsonify
import requests
import urllib3
import re
import os
import time
import threading
from datetime import datetime
from urllib.parse import unquote

urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)

app = Flask(__name__)

# ====================== CẤU HÌNH ======================
BASE = os.environ.get("AUTOB_BASE_URL", "https://autobcr.com").rstrip("/")
LOGIN_URL = f"{BASE}/login"
LOBBY_URL = f"{BASE}/ae/lobby"
GETNEWRESULT_URL = f"{BASE}/baccarat/getnewresult"

USERNAME = os.environ.get("AUTOB_USERNAME", "bucumh")
PASSWORD = os.environ.get("AUTOB_PASSWORD", "123456")

CACHE_DURATION = int(os.environ.get("CACHE_DURATION", "5"))

autob_session = requests.Session()
autob_session.verify = False
autob_session.headers.update({
    'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36',
    'Accept': 'text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8',
    'Accept-Language': 'vi-VN,vi;q=0.9,en-US;q=0.8,en;q=0.7'
})

# Biến lưu cache dữ liệu thô và trạng thái phiên
cached_data = None
cache_timestamp = None
is_authenticated = False
data_lock = threading.Lock()


# ====================== HÀM HỖ TRỢ ======================
def normalize_result(results_str: str):
    """Chuẩn hóa chuỗi kết quả, chỉ giữ B/P/T"""
    results_str = results_str.upper()
    filtered = [c for c in results_str if c in ('B', 'P', 'T')]
    return ''.join(filtered)


def get_csrf_token(html):
    match = re.search(r'<meta\s+name="csrf-token"\s+content="([^"]+)"', html)
    return match.group(1) if match else None


# ====================== ĐĂNG NHẬP ======================
def login_autob():
    global is_authenticated
    try:
        autob_session.cookies.clear()
        get_resp = autob_session.get(LOGIN_URL, timeout=30)
        token = get_csrf_token(get_resp.text)

        form_data = {
            'username': USERNAME,
            'password': PASSWORD,
            '_token': token,
            'action': 'Login'
        }
        headers = {
            'Referer': LOGIN_URL,
            'Origin': BASE,
            'Content-Type': 'application/x-www-form-urlencoded'
        }
        login_resp = autob_session.post(LOGIN_URL, data=form_data, headers=headers, timeout=30)
        is_authenticated = login_resp.status_code == 200 and '/login' not in login_resp.url
        if not is_authenticated and login_resp.status_code == 200:
            # Fallback nếu server giữ URL /login nhưng trả về thành công không còn form login
            is_authenticated = 'name="password"' not in login_resp.text
        return is_authenticated
    except Exception as e:
        is_authenticated = False
        print(f'Login error: {e}', flush=True)
        return False


def go_to_lobby_autob():
    try:
        resp = autob_session.get(LOBBY_URL, timeout=30)
        return resp.status_code == 200 and '/login' not in resp.url
    except Exception as e:
        print(f'Lobby error: {e}', flush=True)
        return False


def ensure_session(force=False):
    """Đảm bảo session đã đăng nhập và vào lobby"""
    global is_authenticated
    if is_authenticated and not force:
        return True
    print('🔄 Đang đăng nhập lại autobcr...', flush=True)
    if not login_autob():
        print('❌ Đăng nhập thất bại!', flush=True)
        return False
    go_to_lobby_autob()
    print('✅ Đã vào lobby', flush=True)
    return True


# ====================== LẤY DỮ LIỆU GỐC ======================
def _request_autob_result():
    xsrf_token = ''
    xsrf_cookie = autob_session.cookies.get("XSRF-TOKEN")
    if xsrf_cookie:
        xsrf_token = unquote(xsrf_cookie)

    headers = {
        'Referer': LOBBY_URL,
        'Origin': BASE,
        'X-Requested-With': 'XMLHttpRequest',
        'X-XSRF-TOKEN': xsrf_token,
        'Content-Type': 'application/x-www-form-urlencoded; charset=UTF-8'
    }
    form_data = {'gameCode': 'ae'}
    return autob_session.post(GETNEWRESULT_URL, data=form_data, headers=headers, timeout=30)


def fetch_autob_data():
    """Lấy dữ liệu gốc từ autobcr.com, tự relogin nếu hết hạn session"""
    global is_authenticated
    try:
        if not ensure_session():
            return []

        resp = _request_autob_result()
        need_relogin = resp.status_code in (401, 403, 419) or '/login' in resp.url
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

        if not json_data or not json_data.get('data'):
            return []

        result = []
        for item in json_data['data']:
            result.append({
                "table_name": item.get('table_name', ''),
                "result": normalize_result(item.get('result', '')),
                "shoeId": item.get('shoeId', ''),
                "round": item.get('round', '')
            })
        return result
    except Exception as e:
        print(f'Fetch autob error: {e}', flush=True)
        return []


def fetch_data_with_cache():
    """Tải dữ liệu gốc từ autob có cache"""
    global cached_data, cache_timestamp

    with data_lock:
        if cache_timestamp and (time.time() - cache_timestamp) < CACHE_DURATION:
            return cached_data

        data = fetch_autob_data()
        if not data:
            if cached_data:
                print("⚠️ Không có dữ liệu mới, dùng cache cũ", flush=True)
                return cached_data
            return None

        cached_data = data
        cache_timestamp = time.time()
        print(f"✅ Đã fetch và cache {len(data)} bàn", flush=True)
        return cached_data


# ====================== API GỐC ======================
@app.route("/", methods=["GET"])
@app.route("/health", methods=["GET"])
def health_check():
    return jsonify({
        "status": "ok",
        "authenticated": is_authenticated,
        "hasCache": cached_data is not None
    })


@app.route("/bcr/all", methods=["GET"])
def api_all():
    """Lấy tất cả dữ liệu gốc các bàn"""
    data = fetch_data_with_cache()
    if data is None:
        return jsonify({"error": "Không thể tải dữ liệu"}), 500

    return jsonify({
        "success": True,
        "lastUpdate": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
        "total": len(data),
        "data": data
    })


@app.route("/bcr/room/<room_id>", methods=["GET"])
def api_by_room(room_id):
    """Lấy dữ liệu gốc của phòng cụ thể"""
    data = fetch_data_with_cache()
    if data is None:
        return jsonify({"error": "Không thể tải dữ liệu"}), 500

    found = next((item for item in data if item["table_name"] == room_id), None)
    if not found:
        return jsonify({"error": f"Không tìm thấy phòng {room_id}"}), 404

    return jsonify({"success": True, "data": found})


@app.route("/bcr/refresh", methods=["POST"])
def refresh_cache():
    """Force refresh cache"""
    global cache_timestamp
    with data_lock:
        cache_timestamp = None
    data = fetch_data_with_cache()
    if data is None:
        return jsonify({"error": "Không thể refresh dữ liệu"}), 500
    return jsonify({"message": "Cache refreshed", "total_rooms": len(data)})


# ====================== MAIN ======================
if __name__ == "__main__":
    print('╔════════════════════════════════════════╗')
    print('║   BACCARAT API - RAW AUTOB DATA        ║')
    print('╚════════════════════════════════════════╝')

    print('[1/2] Đang đăng nhập autobcr...')
    if not login_autob():
        print('❌ Đăng nhập thất bại!')
        exit(1)
    print('✅ Đăng nhập thành công')

    print('[2/2] Đang vào lobby...')
    go_to_lobby_autob()
    print('✅ Vào lobby thành công\n')

    port = int(os.environ.get("PORT", 1111))
    app.run(host="0.0.0.0", port=port, debug=False, use_reloader=False)
