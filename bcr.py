from collections import deque
from datetime import datetime, timezone
from flask import Flask, jsonify, request
import json
import os
import re
import requests
import threading
import time
from urllib.parse import unquote
import urllib3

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
POLL_INTERVAL = int(os.environ.get("POLL_INTERVAL", "5"))
WARMUP_HANDS = int(os.environ.get("WARMUP_HANDS", "30"))
HISTORY_MAX_ITEMS = int(os.environ.get("HISTORY_MAX_ITEMS", "500"))
HISTORY_FILE = os.environ.get("HISTORY_FILE", "/tmp/bcr_shoe_history.json")

autob_session = requests.Session()
autob_session.verify = False
autob_session.headers.update({
    'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36',
    'Accept': 'text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8',
    'Accept-Language': 'vi-VN,vi;q=0.9,en-US;q=0.8,en;q=0.7'
})

# State dữ liệu thô + theo dõi shoe/dự đoán
cached_data = None
cache_timestamp = None
is_authenticated = False
data_lock = threading.Lock()
fetch_lock = threading.Lock()

# active_shoes[table_name] = {
#     "raw_result": str,
#     "started_at": str,
#     "updated_at": str,
#     "predictions": [{"round": int, "predicted": "B"|"P"|"T", "actual": str, "outcome": str, "correct": bool}],
#     "next_prediction": "B"|"P"|"T"|None,
# }
active_shoes = {}
completed_shoes = deque(maxlen=HISTORY_MAX_ITEMS)
shoe_seq_counter = 0
poller_started = False
poller_lock = threading.Lock()


def _utc_now_str():
    return datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S")


def _load_history_from_disk():
    global shoe_seq_counter
    if not os.path.exists(HISTORY_FILE):
        return
    try:
        with open(HISTORY_FILE, "r", encoding="utf-8") as f:
            items = json.load(f)
        if isinstance(items, list):
            for item in items[-HISTORY_MAX_ITEMS:]:
                completed_shoes.append(item)
            if completed_shoes:
                shoe_seq_counter = max(x.get("shoe_seq", 0) for x in completed_shoes)
    except Exception as e:
        print(f"⚠️ Không đọc được file history: {e}", flush=True)


def _save_history_to_disk():
    try:
        parent = os.path.dirname(HISTORY_FILE)
        if parent:
            os.makedirs(parent, exist_ok=True)
        with open(HISTORY_FILE, "w", encoding="utf-8") as f:
            json.dump(list(completed_shoes), f, ensure_ascii=False)
    except Exception as e:
        print(f"⚠️ Không ghi được file history: {e}", flush=True)


# ====================== HÀM HỖ TRỢ & DỰ ĐOÁN ======================
def normalize_result(results_str: str):
    """Chuẩn hóa chuỗi kết quả, chỉ giữ B/P/T"""
    results_str = (results_str or "").upper()
    return ''.join(c for c in results_str if c in ('B', 'P', 'T'))


def get_csrf_token(html):
    match = re.search(r'<meta\s+name="csrf-token"\s+content="([^"]+)"', html)
    return match.group(1) if match else None


def _pick_unique_max(counts: dict):
    ranked = sorted(counts.items(), key=lambda kv: kv[1], reverse=True)
    if ranked[0][1] > ranked[1][1]:
        return ranked[0][0]
    return None


def predict_next(history: str) -> str:
    """
    Dự đoán kết quả ván tiếp theo ('B', 'P', hoặc 'T') dựa trên chuỗi kết quả đã thu thập.
    Giữ nguyên cả T trong mẫu đối sánh N-gram (độ dài 6 -> 1).
    """
    seq = normalize_result(history)
    if not seq:
        return 'B'

    max_k = min(6, len(seq) - 1)
    for k in range(max_k, 0, -1):
        pattern = seq[-k:]
        counts = {'B': 0, 'P': 0, 'T': 0}
        for i in range(len(seq) - k):
            if seq[i:i + k] == pattern:
                nxt = seq[i + k]
                if nxt in counts:
                    counts[nxt] += 1
        winner = _pick_unique_max(counts)
        if winner is not None:
            return winner

    totals = {'B': seq.count('B'), 'P': seq.count('P'), 'T': seq.count('T')}
    winner = _pick_unique_max(totals)
    return winner if winner is not None else seq[-1]


def _evaluate_hand(predicted: str, actual: str):
    is_correct = (predicted == actual)
    return ("win" if is_correct else "lose"), is_correct


def _calc_stats(predictions: list) -> dict:
    total = len(predictions)
    wins = sum(1 for p in predictions if p["correct"] is True)
    losses = total - wins
    ties_seen = sum(1 for p in predictions if p["actual"] == "T")
    win_rate = round((wins / total) * 100, 2) if total > 0 else 0.0
    return {
        "total_predicted": total,
        "wins": wins,
        "losses": losses,
        "ties_seen": ties_seen,
        "win_rate": win_rate,
    }


def _build_predictions_for_result(raw_result: str) -> tuple:
    """Tính toàn bộ lịch sử dự đoán từ ván WARMUP_HANDS + 1 và dự đoán ván kế tiếp."""
    predictions = []
    n = len(raw_result)
    if n > WARMUP_HANDS:
        for idx in range(WARMUP_HANDS, n):
            pred = predict_next(raw_result[:idx])
            actual = raw_result[idx]
            outcome, correct = _evaluate_hand(pred, actual)
            predictions.append({
                "round": idx + 1,
                "predicted": pred,
                "actual": actual,
                "outcome": outcome,
                "correct": correct,
            })
    next_pred = predict_next(raw_result) if n >= WARMUP_HANDS else None
    return predictions, next_pred


def _archive_completed_shoe(table_name: str, shoe_state: dict):
    global shoe_seq_counter
    if not shoe_state or not shoe_state.get("predictions"):
        return

    shoe_seq_counter += 1
    predictions = shoe_state["predictions"]
    archived = {
        "shoe_seq": shoe_seq_counter,
        "table_name": table_name,
        "started_at": shoe_state["started_at"],
        "ended_at": _utc_now_str(),
        "total_hands": len(shoe_state["raw_result"]),
        "warmup_hands": WARMUP_HANDS,
        "raw_result": shoe_state["raw_result"],
        "stats": _calc_stats(predictions),
        "predictions": predictions,
    }
    completed_shoes.appendleft(archived)
    _save_history_to_disk()
    print(
        f"📦 Lưu bàn xong {table_name} | {archived['total_hands']} ván | "
        f"win_rate={archived['stats']['win_rate']}%",
        flush=True,
    )


def _sync_shoes_locked(items: list):
    """Cập nhật state từng bàn và phát hiện hết bàn / xào bài mới (gọi bên trong data_lock)."""
    now = _utc_now_str()
    for item in items:
        table_name = item["table_name"]
        curr = item["result"]
        prev_state = active_shoes.get(table_name)

        if prev_state is None:
            preds, next_pred = _build_predictions_for_result(curr)
            active_shoes[table_name] = {
                "raw_result": curr,
                "started_at": now,
                "updated_at": now,
                "predictions": preds,
                "next_prediction": next_pred,
            }
            continue

        prev_res = prev_state["raw_result"]
        if curr == prev_res:
            continue

        # Phát hiện xào bài / reset shoe mới
        is_reset = len(curr) < len(prev_res) or not curr.startswith(prev_res)
        if is_reset:
            _archive_completed_shoe(table_name, prev_state)
            preds, next_pred = _build_predictions_for_result(curr)
            active_shoes[table_name] = {
                "raw_result": curr,
                "started_at": now,
                "updated_at": now,
                "predictions": preds,
                "next_prediction": next_pred,
            }
            continue

        # Bàn hiện tại có thêm ván mới: dự đoán tuần tự từng ván mới thêm
        preds = prev_state["predictions"]
        for idx in range(len(prev_res), len(curr)):
            if idx >= WARMUP_HANDS:
                pred = (
                    prev_state["next_prediction"]
                    if idx == len(prev_res) and prev_state["next_prediction"] is not None
                    else predict_next(curr[:idx])
                )
                actual = curr[idx]
                outcome, correct = _evaluate_hand(pred, actual)
                preds.append({
                    "round": idx + 1,
                    "predicted": pred,
                    "actual": actual,
                    "outcome": outcome,
                    "correct": correct,
                })

        prev_state["raw_result"] = curr
        prev_state["updated_at"] = now
        prev_state["next_prediction"] = predict_next(curr) if len(curr) >= WARMUP_HANDS else None


def _format_table_prediction(table_name: str, shoe_state: dict) -> dict:
    raw = shoe_state["raw_result"]
    hand_count = len(raw)
    if hand_count == 0:
        status = "shuffling"
    elif hand_count < WARMUP_HANDS:
        status = "collecting"
    else:
        status = "predicting"

    preds = shoe_state["predictions"]
    return {
        "table_name": table_name,
        "status": status,
        "hand_count": hand_count,
        "warmup_hands": WARMUP_HANDS,
        "remaining_to_predict": max(0, WARMUP_HANDS - hand_count),
        "result": raw,
        "next_round": hand_count + 1,
        "next_prediction": shoe_state["next_prediction"],
        "stats": _calc_stats(preds),
        "predictions": preds,
        "started_at": shoe_state["started_at"],
        "updated_at": shoe_state["updated_at"],
    }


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
                "goodRoad": item.get('goodRoad', '')
            })
        return result
    except Exception as e:
        print(f'Fetch autob error: {e}', flush=True)
        return []


def fetch_data_with_cache(force=False):
    """Tải dữ liệu gốc từ autob có cache và đồng bộ trạng thái dự đoán"""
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
            print(f'Poller error: {e}', flush=True)
        time.sleep(POLL_INTERVAL)


def start_poller():
    global poller_started
    with poller_lock:
        if poller_started:
            return
        _load_history_from_disk()
        t = threading.Thread(target=_poll_loop, daemon=True, name="autobcr-poller")
        t.start()
        poller_started = True
        print(f"🚀 Đã bật background poller ({POLL_INTERVAL}s/lần)", flush=True)


# ====================== API GỐC & DỰ ĐOÁN ======================
@app.route("/", methods=["GET"])
@app.route("/health", methods=["GET"])
def health_check():
    with data_lock:
        active_count = len(active_shoes)
        history_count = len(completed_shoes)
    return jsonify({
        "status": "ok",
        "authenticated": is_authenticated,
        "hasCache": cached_data is not None,
        "activeTables": active_count,
        "completedShoes": history_count
    })


@app.route("/bcr/all", methods=["GET"])
def api_all():
    """Lấy tất cả dữ liệu gốc các bàn"""
    data = fetch_data_with_cache()
    if data is None:
        return jsonify({"error": "Không thể tải dữ liệu"}), 500

    return jsonify({
        "success": True,
        "lastUpdate": _utc_now_str(),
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


@app.route("/bcr/predict", methods=["GET"])
def api_predict_all():
    """Trạng thái dự đoán hiện tại (từ ván 31) và đúng/sai từng ván của mọi bàn"""
    data = fetch_data_with_cache()
    if data is None and not active_shoes:
        return jsonify({"error": "Không thể tải dữ liệu"}), 500

    with data_lock:
        tables = [
            _format_table_prediction(t, state)
            for t, state in active_shoes.items()
        ]
    return jsonify({
        "success": True,
        "lastUpdate": _utc_now_str(),
        "warmupHands": WARMUP_HANDS,
        "total": len(tables),
        "data": tables
    })


@app.route("/bcr/predict/<room_id>", methods=["GET"])
def api_predict_room(room_id):
    """Trạng thái dự đoán hiện tại (từ ván 31) và đúng/sai từng ván của 1 bàn"""
    fetch_data_with_cache()
    with data_lock:
        state = active_shoes.get(room_id)
        if not state:
            return jsonify({"error": f"Không tìm thấy phòng {room_id}"}), 404
        payload = _format_table_prediction(room_id, state)

    return jsonify({"success": True, "data": payload})


@app.route("/bcr/history", methods=["GET"])
def api_history_all():
    """Danh sách các bàn đã chơi xong / xào bài mới kèm kết quả dự đoán và đúng/sai"""
    table_filter = request.args.get("table")
    limit = request.args.get("limit", default=50, type=int)
    limit = max(1, min(limit, HISTORY_MAX_ITEMS))

    with data_lock:
        items = list(completed_shoes)

    if table_filter:
        items = [x for x in items if x["table_name"] == table_filter]

    return jsonify({
        "success": True,
        "total": len(items[:limit]),
        "totalStored": len(items),
        "data": items[:limit]
    })


@app.route("/bcr/history/<room_id>", methods=["GET"])
def api_history_room(room_id):
    """Lịch sử các bàn đã xong của riêng một phòng"""
    limit = request.args.get("limit", default=50, type=int)
    limit = max(1, min(limit, HISTORY_MAX_ITEMS))

    with data_lock:
        items = [x for x in completed_shoes if x["table_name"] == room_id]

    return jsonify({
        "success": True,
        "table_name": room_id,
        "total": len(items[:limit]),
        "data": items[:limit]
    })


@app.route("/bcr/refresh", methods=["POST"])
def refresh_cache():
    """Force refresh cache"""
    data = fetch_data_with_cache(force=True)
    if data is None:
        return jsonify({"error": "Không thể refresh dữ liệu"}), 500
    return jsonify({"message": "Cache refreshed", "total_rooms": len(data)})


# Tự bật poller nền khi chạy dưới gunicorn (trừ khi DISABLE_POLLER=1 khi test)
if os.environ.get("DISABLE_POLLER") != "1":
    start_poller()


# ====================== MAIN ======================
if __name__ == "__main__":
    print('╔════════════════════════════════════════╗')
    print('║   BACCARAT API - RAW AUTOB DATA        ║')
    print('╚════════════════════════════════════════╝')

    port = int(os.environ.get("PORT", 1111))
    app.run(host="0.0.0.0", port=port, debug=False, use_reloader=False)
