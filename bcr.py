from collections import deque
from datetime import datetime, timezone
from flask import Flask, jsonify, request, send_from_directory
import json
import math
import os
import re
import requests
import threading
import time
from urllib.parse import unquote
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
WARMUP_HANDS = int(os.environ.get("WARMUP_HANDS", "30"))
EVAL_END_HAND = int(os.environ.get("EVAL_END_HAND", "45"))
MAX_ENTRY_HAND = int(os.environ.get("MAX_ENTRY_HAND", "50"))
QUALIFY_MIN_WIN_RATE = float(os.environ.get("QUALIFY_MIN_WIN_RATE", "60.0"))
QUALIFY_MAX_WIN_RATE = float(os.environ.get("QUALIFY_MAX_WIN_RATE", "75.0"))
MAX_EVAL_LOSE_STREAK = int(os.environ.get("MAX_EVAL_LOSE_STREAK", "2"))
MIN_BET_CONFIDENCE = float(os.environ.get("MIN_BET_CONFIDENCE", "2.5"))
CTW_CLAMP_LO = 0.40
CTW_CLAMP_HI = 0.60
MAX_R1_CHOP_6 = int(os.environ.get("MAX_R1_CHOP_6", "3"))
MAX_ROADS_B_PCT = float(os.environ.get("MAX_ROADS_B_PCT", "62.0"))
MARTINGALE_STAKES = [1, 2, 4, 8]
BANKROLL_UNITS = float(sum(MARTINGALE_STAKES))
TAKE_PROFIT_PCT = float(os.environ.get("TAKE_PROFIT_PCT", "30.0"))
HISTORY_MAX_ITEMS = int(os.environ.get("HISTORY_MAX_ITEMS", "500"))
HISTORY_FILE = os.environ.get("HISTORY_FILE", "/tmp/bcr_shoe_history.json")
PICK_HISTORY_FILE = os.environ.get("PICK_HISTORY_FILE", "/tmp/bcr_pick_history.json")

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

# Chọn tự động 1 bàn tốt nhất tại một thời điểm (sau cửa sổ 31..45)
active_pick = None
pick_history = deque(maxlen=HISTORY_MAX_ITEMS)
pick_seq_counter = 0
traded_shoe_uids = set()

poller_started = False
poller_lock = threading.Lock()


def _utc_now_str():
    return datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S")


def _load_json_deque(path: str, target_deque: deque, seq_key: str) -> int:
    if not os.path.exists(path):
        return 0
    try:
        with open(path, "r", encoding="utf-8") as f:
            items = json.load(f)
        if isinstance(items, list):
            for item in items[-HISTORY_MAX_ITEMS:]:
                target_deque.append(item)
            if target_deque:
                return max(x.get(seq_key, 0) for x in target_deque)
    except Exception as e:
        print(f"⚠️ Không đọc được {path}: {e}", flush=True)
    return 0


def _save_json_deque(path: str, source_deque: deque):
    try:
        parent = os.path.dirname(path)
        if parent:
            os.makedirs(parent, exist_ok=True)
        with open(path, "w", encoding="utf-8") as f:
            json.dump(list(source_deque), f, ensure_ascii=False)
    except Exception as e:
        print(f"⚠️ Không ghi được {path}: {e}", flush=True)


def _load_history_from_disk():
    global shoe_seq_counter, pick_seq_counter
    shoe_seq_counter = _load_json_deque(HISTORY_FILE, completed_shoes, "shoe_seq")
    pick_seq_counter = _load_json_deque(PICK_HISTORY_FILE, pick_history, "pick_seq")


def _save_history_to_disk():
    _save_json_deque(HISTORY_FILE, completed_shoes)


def _save_pick_history_to_disk():
    _save_json_deque(PICK_HISTORY_FILE, pick_history)


# ====================== HÀM HỖ TRỢ & DỰ ĐOÁN ======================
def normalize_result(results_str: str):
    """Chuẩn hóa chuỗi kết quả, chỉ giữ B/P/T"""
    results_str = (results_str or "").upper()
    return ''.join(c for c in results_str if c in ('B', 'P', 'T'))


def get_csrf_token(html):
    match = re.search(r'<meta\s+name="csrf-token"\s+content="([^"]+)"', html)
    return match.group(1) if match else None


def _derive_road_step(cols: list, k: int):
    """Tính 1 ô cầu phụ độ trễ k tại cuối cols: 'B' (Đỏ/đều nhịp) hoặc 'P' (Xanh/lệch nhịp)."""
    c = len(cols) - 1
    r = len(cols[c])
    if not ((c == k and r >= 2) or (c > k)):
        return None
    if r == 1:
        return 'B' if len(cols[c - 1]) == len(cols[c - 1 - k]) else 'P'
    ref_len = len(cols[c - k])
    return 'P' if ref_len == r - 1 else 'B'


def _calc_r1_chop_6(big_eye_boy: str) -> int:
    tail = big_eye_boy[-6:]
    return sum(1 for i in range(1, len(tail)) if tail[i] != tail[i - 1])


def build_derived_roads(raw_result: str) -> dict:
    """
    Dựng Đại lộ (Big Road, bỏ qua T) và 3 bảng cầu phụ theo chuẩn B (Đỏ/thuận) / P (Xanh/lệch):
    - big_eye_boy (k=1)
    - small_road (k=2)
    - cockroach_pig (k=3)
    """
    seq = normalize_result(raw_result)
    cols = []
    roads = {1: [], 2: [], 3: []}

    for ch in seq:
        if ch not in ('B', 'P'):
            continue
        if not cols or cols[-1][0] != ch:
            cols.append([ch])
        else:
            cols[-1].append(ch)
        for k in (1, 2, 3):
            mark = _derive_road_step(cols, k)
            if mark is not None:
                roads[k].append(mark)

    r1_str = ''.join(roads[1])
    r2_str = ''.join(roads[2])
    r3_str = ''.join(roads[3])
    tail_all = r1_str[-8:] + r2_str[-8:] + r3_str[-8:]
    roads_b_pct = round(tail_all.count('B') / len(tail_all) * 100.0, 2) if tail_all else 0.0

    return {
        "bead_road": seq,
        "big_road_cols": [''.join(c) for c in cols],
        "big_eye_boy": r1_str,
        "small_road": r2_str,
        "cockroach_pig": r3_str,
        "r1_chop_6": _calc_r1_chop_6(r1_str),
        "roads_b_pct": roads_b_pct,
    }


def _ctw_series(bits: list, depth: int = 4, track_from: int = 12) -> tuple:
    """Context Tree Weighting 1 lượt O(n): trả (series[i], final_prob) trước khi thấy bits[i]."""
    if len(bits) <= depth:
        return {}, 0.5
    tree = {"c0": 0, "c1": 0, "lpe": 0.0, "lpw": 0.0, 0: None, 1: None}

    def _log_add_half(la: float, lb: float) -> float:
        m = max(la, lb)
        return m + math.log(0.5 * math.exp(la - m) + 0.5 * math.exp(lb - m))

    def _qry(node: dict, ctx: list, d: int) -> float:
        pe1 = (node["c1"] + 0.5) / (node["c0"] + node["c1"] + 1.0)
        if d == 0:
            return pe1
        b = ctx[d - 1]
        pc = 0.5 if node[b] is None else _qry(node[b], ctx, d - 1)
        lp0 = node[0]["lpw"] if node[0] else 0.0
        lp1 = node[1]["lpw"] if node[1] else 0.0
        w_leaf = 1.0 / (1.0 + math.exp(max(-20.0, min(20.0, -(node["lpe"] - (lp0 + lp1))))))
        return w_leaf * pe1 + (1.0 - w_leaf) * pc

    def _upd(node: dict, ctx: list, d: int, nxt: int):
        c_n = node["c1"] if nxt == 1 else node["c0"]
        node["lpe"] += math.log((c_n + 0.5) / (node["c0"] + node["c1"] + 1.0))
        if nxt == 1:
            node["c1"] += 1
        else:
            node["c0"] += 1
        if d == 0:
            node["lpw"] = node["lpe"]
            return
        b = ctx[d - 1]
        if node[b] is None:
            node[b] = {"c0": 0, "c1": 0, "lpe": 0.0, "lpw": 0.0, 0: None, 1: None}
        _upd(node[b], ctx, d - 1, nxt)
        lp0 = node[0]["lpw"] if node[0] else 0.0
        lp1 = node[1]["lpw"] if node[1] else 0.0
        node["lpw"] = _log_add_half(node["lpe"], lp0 + lp1)

    ser = {}
    for i in range(depth, len(bits)):
        if i >= track_from:
            ser[i] = _qry(tree, bits[i - depth:i], depth)
        _upd(tree, bits[i - depth:i], depth, bits[i])
    fin = _qry(tree, bits[-depth:], depth)
    ser[len(bits)] = fin
    return ser, fin


def _ctw_prob_1(bits: list, depth: int = 4) -> float:
    return _ctw_series(bits, depth, len(bits))[1]


def _hmm_series(bp: list, p_tr: float = 0.62, p_ch: float = 0.38, stick: float = 0.88, track_from: int = 12) -> tuple:
    """2-State Hidden Markov Filter 1 lượt O(n): trả (series[i], final_p_same)."""
    if len(bp) < 6:
        return {}, 0.5
    p0 = p1 = 0.5
    sw = 1.0 - stick
    ser = {}
    for i in range(1, len(bp)):
        if i >= track_from:
            ser[i] = (p0 * stick + p1 * sw) * p_tr + (p1 * stick + p0 * sw) * p_ch
        same = (bp[i] == bp[i - 1])
        e0 = p_tr if same else (1.0 - p_tr)
        e1 = p_ch if same else (1.0 - p_ch)
        np0 = (p0 * stick + p1 * sw) * e0
        np1 = (p1 * stick + p0 * sw) * e1
        s = np0 + np1
        p0, p1 = np0 / s, np1 / s
    fin = (p0 * stick + p1 * sw) * p_tr + (p1 * stick + p0 * sw) * p_ch
    ser[len(bp)] = fin
    return ser, fin


def _hmm_prob_same(bp: list, p_tr: float = 0.62, p_ch: float = 0.38, stick: float = 0.88) -> float:
    return _hmm_series(bp, p_tr, p_ch, stick, len(bp))[1]


def predict_details(history: str) -> dict:
    """
    Ensemble 75% Multi-Horizon Regime Adaptive + 25% Online Multiplicative Hedge (BMA):
    - 6 expert causal: CTW(4) toàn bàn, CTW(3) 24 tay, HMM(0.88), HMM nhanh(24 tay, 0.80), Follow-1, Period-2
    - Online Hedge tự tăng trọng số cho expert đang khớp nhịp riêng của chính shoe hiện tại (eta=0.35, decay=0.96)
    - 3 bảng cầu phụ (9 dấu cuối đếm 'B') điều phối Follow-1 vs Period-2 + Capped EWMA Balance
    - Cổng MIN_BET_CONFIDENCE=3.0 bỏ qua ván 50/50 nhưng giữ tỷ lệ đặt > 80% số ván.
    """
    seq = normalize_result(history)
    bp = [c for c in seq if c in ('B', 'P')]
    nb = len(bp)
    if nb < 12:
        side = 'B' if (not bp or bp[-1] == 'P') else 'P'
        return {
            "side": side,
            "prob_B": 0.5,
            "prob_P": 0.5,
            "confidence": 0.0,
            "components": {
                "ctw_B": 0.5, "ctw_short_B": 0.5, "hmm_B": 0.5, "hmm_fast_B": 0.5,
                "hedge_B": 0.5, "roads_order_b": 0.5, "follow1_B": 0.5, "period2_B": 0.5, "bias_B": 0.5068,
            },
        }

    sim_cols = []
    sr1, sr2, sr3 = [], [], []
    for ch in bp:
        if not sim_cols or sim_cols[-1][0] != ch:
            sim_cols.append([ch])
        else:
            sim_cols[-1].append(ch)
        for k, arr in ((1, sr1), (2, sr2), (3, sr3)):
            mk = _derive_road_step(sim_cols, k)
            if mk is not None:
                arr.append(mk)

    cur_side = bp[-1]
    bits = [1 if c == 'B' else 0 for c in bp]

    # 1) Chuỗi causal CTW (khống chế biên 0.40..0.60 chống gai xác suất) & HMM
    ser_ctw4, raw_ctw_b = _ctw_series(bits, 4, 12)
    ser_hmm, p_hmm_same = _hmm_series(bp, 0.62, 0.38, 0.88, 12)
    p_ctw_b = max(CTW_CLAMP_LO, min(CTW_CLAMP_HI, raw_ctw_b))
    p_ctw_short_b = max(CTW_CLAMP_LO, min(CTW_CLAMP_HI, _ctw_prob_1(bits[-24:], 3)))
    p_hmm_b = p_hmm_same if cur_side == 'B' else (1.0 - p_hmm_same)
    p_hmm_fast_same = _hmm_prob_same(bp[-24:], 0.64, 0.36, 0.80)
    p_hmm_fast_b = p_hmm_fast_same if cur_side == 'B' else (1.0 - p_hmm_fast_same)

    # 2) Online Multiplicative Hedge (Bayesian Model Averaging cập nhật từng tay 12..nb-1)
    log_w = [0.0] * 6
    eta = 0.35
    for j in range(12, nb):
        c4_j = max(CTW_CLAMP_LO, min(CTW_CLAMP_HI, ser_ctw4[j]))
        c3_j = max(CTW_CLAMP_LO, min(CTW_CLAMP_HI, _ctw_prob_1(bits[max(0, j - 24):j], 3)))
        hm_j = ser_hmm[j] if bp[j - 1] == 'B' else (1.0 - ser_hmm[j])
        hf_s = _hmm_prob_same(bp[max(0, j - 24):j], 0.64, 0.36, 0.80)
        hf_j = hf_s if bp[j - 1] == 'B' else (1.0 - hf_s)
        f1_j = 0.53 if bp[j - 1] == 'B' else 0.47
        p2_j = 0.52 if bp[j - 2] == 'B' else 0.48
        y = 1.0 if bp[j] == 'B' else 0.0
        for ie, ep in enumerate((c4_j, c3_j, hm_j, hf_j, f1_j, p2_j)):
            p_hit = ep if y == 1.0 else (1.0 - ep)
            log_w[ie] = 0.96 * log_w[ie] + eta * math.log(max(0.1, p_hit))

    # 3) Derived-Road Orderliness & Multi-Horizon Base
    r_tail = sr1[-3:] + sr2[-3:] + sr3[-3:]
    b_order = (r_tail.count('B') / len(r_tail)) if r_tail else 0.5

    p_f1_b = 0.53 if cur_side == 'B' else 0.47
    p_p2_b = 0.52 if bp[-2] == 'B' else 0.48
    tail18 = bp[-18:]
    w_sum = 0.0
    b_sum = 0.0
    for k, ch in enumerate(reversed(tail18)):
        w = 0.9 ** k
        w_sum += w
        if ch == 'B':
            b_sum += w
    ew_b = (b_sum / w_sum) if w_sum > 0.0 else 0.5
    p_b_bias = 0.5068 + max(-0.04, min(0.04, (ew_b - 0.5) * 0.40))

    if b_order >= 0.55:
        w_f1, w_p2, w_bias = 0.25, 0.08, 0.12
    else:
        w_f1, w_p2, w_bias = 0.08, 0.17, 0.20

    p_base = (
        0.15 * p_ctw_b
        + 0.15 * p_ctw_short_b
        + 0.15 * p_hmm_b
        + 0.10 * p_hmm_fast_b
        + w_f1 * p_f1_b
        + w_p2 * p_p2_b
        + w_bias * p_b_bias
    )

    mx_l = max(log_w)
    ws = [math.exp(l - mx_l) for l in log_w]
    sw = sum(ws) or 1.0
    ws_soft = [0.5 * (w / sw) + 0.5 / 6.0 for w in ws]
    p_hedge = sum(w * e for w, e in zip(ws_soft, (p_ctw_b, p_ctw_short_b, p_hmm_b, p_hmm_fast_b, p_f1_b, p_p2_b)))

    p_b = 0.75 * p_base + 0.25 * p_hedge
    side = 'B' if p_b >= 0.5 else 'P'
    return {
        "side": side,
        "prob_B": round(p_b, 4),
        "prob_P": round(1.0 - p_b, 4),
        "confidence": round(abs(p_b - 0.5) * 200.0, 2),
        "components": {
            "ctw_B": round(p_ctw_b, 4),
            "ctw_short_B": round(p_ctw_short_b, 4),
            "hmm_B": round(p_hmm_b, 4),
            "hmm_fast_B": round(p_hmm_fast_b, 4),
            "hedge_B": round(p_hedge, 4),
            "roads_order_b": round(b_order, 4),
            "follow1_B": round(p_f1_b, 4),
            "period2_B": round(p_p2_b, 4),
            "bias_B": round(p_b_bias, 4),
        },
    }


def predict_next(history: str) -> str:
    return predict_details(history)["side"]


def _evaluate_hand(predicted: str, actual: str):
    if actual == 'T':
        return "tie_push", None
    is_correct = (predicted == actual)
    return ("win" if is_correct else "lose"), is_correct


def _calc_stats(predictions: list) -> dict:
    total = len(predictions)
    wins = sum(1 for p in predictions if p["outcome"] == "win")
    losses = sum(1 for p in predictions if p["outcome"] == "lose")
    ties_seen = sum(1 for p in predictions if p["outcome"] == "tie_push")
    decided = wins + losses
    win_rate = round((wins / decided) * 100, 2) if decided > 0 else 0.0
    return {
        "total_predicted": total,
        "wins": wins,
        "losses": losses,
        "ties_seen": ties_seen,
        "win_rate": win_rate,
    }


def _make_bet_signal(bet_status: str, next_detail, step: int):
    if bet_status != "trading" or not next_detail:
        return False, None, {
            "action": "STOPPED" if bet_status != "trading" else "WAITING",
            "side": next_detail["side"] if next_detail else None,
            "confidence": next_detail["confidence"] if next_detail else None,
            "min_confidence": MIN_BET_CONFIDENCE,
            "step": None,
            "stake": 0,
        }
    conf = next_detail["confidence"]
    if conf < MIN_BET_CONFIDENCE:
        return False, None, {
            "action": "SKIP_LOW_CONF",
            "side": next_detail["side"],
            "confidence": conf,
            "min_confidence": MIN_BET_CONFIDENCE,
            "step": step + 1,
            "stake": 0,
        }
    nb = {
        "side": next_detail["side"],
        "step": step + 1,
        "stake": MARTINGALE_STAKES[step],
        "confidence": conf,
    }
    return True, nb, {"action": "BET", **nb, "min_confidence": MIN_BET_CONFIDENCE}


def _compute_strategy(raw_result: str, predictions: list, next_prediction, next_detail=None):
    """
    Kiểm định cửa sổ ván 31..45 (tỉ lệ thắng >= QUALIFY_MIN_WIN_RATE, không gãy 4 tay,
    và cầu phụ Big Eye Boy không đảo loạn 5/5 lần ở r1_chop_6),
    nếu đạt chuẩn thì mô phỏng vào bàn từ ván 46 với gấp thếp 1-2-4-8, chốt lời +30%.
    """
    hand_count = len(raw_result)
    eval_preds = [p for p in predictions if WARMUP_HANDS < p["round"] <= EVAL_END_HAND]
    e_wins = e_losses = e_ties = cur_streak = max_streak = 0
    for p in eval_preds:
        if p["outcome"] == "tie_push":
            e_ties += 1
        elif p["outcome"] == "win":
            e_wins += 1
            cur_streak = 0
        else:
            e_losses += 1
            cur_streak += 1
            if cur_streak > max_streak:
                max_streak = cur_streak

    e_decided = e_wins + e_losses
    e_win_rate = round((e_wins / e_decided) * 100, 2) if e_decided > 0 else 0.0
    martingale_survived = max_streak <= MAX_EVAL_LOSE_STREAK
    eval_complete = hand_count >= EVAL_END_HAND

    eval_roads = build_derived_roads(raw_result[:EVAL_END_HAND])
    r1_chop_6 = eval_roads["r1_chop_6"]

    qualified = (
        eval_complete
        and QUALIFY_MIN_WIN_RATE <= e_win_rate < QUALIFY_MAX_WIN_RATE
        and martingale_survived
        and r1_chop_6 <= MAX_R1_CHOP_6
        and eval_roads["roads_b_pct"] < MAX_ROADS_B_PCT
    ) if eval_complete else None

    eval_window = {
        "from_round": WARMUP_HANDS + 1,
        "to_round": EVAL_END_HAND,
        "complete": eval_complete,
        "wins": e_wins,
        "losses": e_losses,
        "ties": e_ties,
        "win_rate": e_win_rate,
        "min_win_rate": QUALIFY_MIN_WIN_RATE,
        "max_win_rate": QUALIFY_MAX_WIN_RATE,
        "max_lose_streak": max_streak,
        "martingale_4_survived": martingale_survived,
        "r1_chop_6": r1_chop_6,
        "max_r1_chop_6": MAX_R1_CHOP_6,
        "roads_b_pct": eval_roads["roads_b_pct"],
        "max_roads_b_pct": MAX_ROADS_B_PCT,
        "qualified": qualified,
    }

    if hand_count == 0:
        phase = "shuffling"
    elif hand_count < WARMUP_HANDS:
        phase = "collecting"
    elif not eval_complete:
        phase = "evaluating"
    elif not qualified:
        phase = "skipped"
    else:
        phase = "trading"

    session = {
        "bankroll_units": BANKROLL_UNITS,
        "take_profit_pct": TAKE_PROFIT_PCT,
        "take_profit_units": round(BANKROLL_UNITS * TAKE_PROFIT_PCT / 100.0, 2),
        "pnl_units": 0.0,
        "pnl_pct": 0.0,
        "current_step": 1,
        "next_stake": MARTINGALE_STAKES[0] if qualified else None,
        "status": phase,
        "trades": [],
    }
    should_bet = False
    next_bet = None
    bet_signal = None

    if qualified:
        step = 0
        pnl = 0.0
        trades = []
        s_status = "trading"
        for p in predictions:
            if p["round"] <= EVAL_END_HAND:
                continue
            step, pnl, trade, s_status = _step_martingale(step, pnl, p)
            trades.append(trade)
            if s_status != "trading":
                break

        phase = s_status
        eff_detail = next_detail or ({"side": next_prediction, "confidence": 100.0} if next_prediction else None)
        should_bet, next_bet, bet_signal = _make_bet_signal(s_status, eff_detail, step)

        session.update({
            "pnl_units": round(pnl, 2),
            "pnl_pct": round((pnl / BANKROLL_UNITS) * 100.0, 2),
            "current_step": (step + 1) if s_status == "trading" else None,
            "next_stake": MARTINGALE_STAKES[step] if s_status == "trading" else None,
            "status": s_status,
            "trades": trades,
        })

    return {
        "phase": phase,
        "qualified": qualified,
        "should_bet": should_bet,
        "next_bet": next_bet,
        "bet_signal": bet_signal,
        "eval_window": eval_window,
        "session": session,
    }


def _step_martingale(step: int, pnl: float, pred_item: dict):
    """Thực hiện 1 ván gấp thếp 4 tay (1-2-4-8); bỏ qua ván nhiễu nếu confidence < MIN_BET_CONFIDENCE."""
    stake = MARTINGALE_STAKES[step]
    conf = pred_item.get("confidence", 100.0)
    if conf < MIN_BET_CONFIDENCE:
        return step, pnl, {
            "round": pred_item["round"],
            "side": pred_item["predicted"],
            "actual": pred_item["actual"],
            "step": step + 1,
            "stake": 0,
            "confidence": conf,
            "outcome": "skip_low_conf",
            "pnl_delta": 0.0,
            "pnl_total": round(pnl, 2),
        }, "trading"

    outcome = pred_item["outcome"]
    if outcome == "tie_push":
        return step, pnl, {
            "round": pred_item["round"],
            "side": pred_item["predicted"],
            "actual": pred_item["actual"],
            "step": step + 1,
            "stake": stake,
            "outcome": "tie_push",
            "pnl_delta": 0.0,
            "pnl_total": round(pnl, 2),
        }, "trading"

    if outcome == "win":
        pnl += stake
        trade = {
            "round": pred_item["round"],
            "side": pred_item["predicted"],
            "actual": pred_item["actual"],
            "step": step + 1,
            "stake": stake,
            "outcome": "win",
            "pnl_delta": float(stake),
            "pnl_total": round(pnl, 2),
        }
        status = "take_profit" if (pnl / BANKROLL_UNITS) * 100.0 >= TAKE_PROFIT_PCT else "trading"
        return 0, pnl, trade, status

    pnl -= stake
    trade = {
        "round": pred_item["round"],
        "side": pred_item["predicted"],
        "actual": pred_item["actual"],
        "step": step + 1,
        "stake": stake,
        "outcome": "lose",
        "pnl_delta": float(-stake),
        "pnl_total": round(pnl, 2),
    }
    next_step = step + 1
    status = "stop_loss" if next_step >= len(MARTINGALE_STAKES) else "trading"
    return next_step, pnl, trade, status


def _build_predictions_for_result(raw_result: str) -> tuple:
    """Tính toàn bộ lịch sử dự đoán từ ván WARMUP_HANDS + 1 và dự đoán ván kế tiếp."""
    predictions = []
    n = len(raw_result)
    if n > WARMUP_HANDS:
        for idx in range(WARMUP_HANDS, n):
            detail = predict_details(raw_result[:idx])
            pred = detail["side"]
            actual = raw_result[idx]
            outcome, correct = _evaluate_hand(pred, actual)
            predictions.append({
                "round": idx + 1,
                "predicted": pred,
                "actual": actual,
                "outcome": outcome,
                "correct": correct,
                "confidence": detail["confidence"],
            })
    next_detail = predict_details(raw_result) if n >= WARMUP_HANDS else None
    next_pred = next_detail["side"] if next_detail else None
    return predictions, next_pred, next_detail


def _archive_completed_shoe(table_name: str, shoe_state: dict):
    global shoe_seq_counter
    if not shoe_state or not shoe_state.get("predictions"):
        return

    shoe_seq_counter += 1
    predictions = shoe_state["predictions"]
    hand_count = len(shoe_state["raw_result"])
    strategy = _compute_strategy(shoe_state["raw_result"], predictions, None)
    archived = {
        "shoe_seq": shoe_seq_counter,
        "table_name": table_name,
        "started_at": shoe_state["started_at"],
        "ended_at": _utc_now_str(),
        "total_hands": hand_count,
        "warmup_hands": WARMUP_HANDS,
        "raw_result": shoe_state["raw_result"],
        "stats": _calc_stats(predictions),
        "strategy": strategy,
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
            preds, next_pred, next_detail = _build_predictions_for_result(curr)
            active_shoes[table_name] = {
                "raw_result": curr,
                "started_at": now,
                "updated_at": now,
                "predictions": preds,
                "next_prediction": next_pred,
                "next_detail": next_detail,
            }
            continue

        prev_res = prev_state["raw_result"]
        if curr == prev_res:
            continue

        # Phát hiện xào bài / reset shoe mới
        is_reset = len(curr) < len(prev_res) or not curr.startswith(prev_res)
        if is_reset:
            _archive_completed_shoe(table_name, prev_state)
            preds, next_pred, next_detail = _build_predictions_for_result(curr)
            active_shoes[table_name] = {
                "raw_result": curr,
                "started_at": now,
                "updated_at": now,
                "predictions": preds,
                "next_prediction": next_pred,
                "next_detail": next_detail,
            }
            continue

        # Bàn hiện tại có thêm ván mới: dự đoán tuần tự từng ván mới thêm
        preds = prev_state["predictions"]
        for idx in range(len(prev_res), len(curr)):
            if idx >= WARMUP_HANDS:
                if idx == len(prev_res) and prev_state.get("next_detail") is not None:
                    detail = prev_state["next_detail"]
                else:
                    detail = predict_details(curr[:idx])
                pred = detail["side"]
                actual = curr[idx]
                outcome, correct = _evaluate_hand(pred, actual)
                preds.append({
                    "round": idx + 1,
                    "predicted": pred,
                    "actual": actual,
                    "outcome": outcome,
                    "correct": correct,
                    "confidence": detail["confidence"],
                })

        prev_state["raw_result"] = curr
        prev_state["updated_at"] = now
        next_detail = predict_details(curr) if len(curr) >= WARMUP_HANDS else None
        prev_state["next_detail"] = next_detail
        prev_state["next_prediction"] = next_detail["side"] if next_detail else None

    _update_active_pick_locked(now)


def _shoe_uid(table_name: str, shoe_state: dict) -> str:
    return f"{table_name}:{shoe_state['started_at']}:{shoe_state['raw_result'][:WARMUP_HANDS]}"


def _finalize_active_pick_locked(now: str):
    global active_pick
    if active_pick is None:
        return
    pnl = active_pick["pnl_units"]
    verdict = "LÃI" if pnl > 0 else ("LỖ" if pnl < 0 else "HÒA")
    status = active_pick["bet_status"] if active_pick["bet_status"] != "trading" else "shoe_ended"
    finished = {
        "pick_seq": active_pick["pick_seq"],
        "table_name": active_pick["table_name"],
        "picked_at": active_pick["picked_at"],
        "ended_at": now,
        "entry_round": active_pick["entry_round"],
        "bet_stop_round": active_pick["bet_stop_round"],
        "exit_round": active_pick["last_processed_round"],
        "status": status,
        "verdict": verdict,
        "bankroll_units": BANKROLL_UNITS,
        "pnl_units": round(pnl, 2),
        "pnl_pct": round((pnl / BANKROLL_UNITS) * 100.0, 2),
        "eval_window": active_pick["eval_window"],
        "trades": active_pick["trades"],
        "tracking_predictions": active_pick["tracking_predictions"],
    }
    pick_history.appendleft(finished)
    _save_pick_history_to_disk()
    print(
        f"🎯 Kết thúc bàn {finished['table_name']} [{verdict} | {status}] | "
        f"ván {finished['entry_round']}→{finished['exit_round']} | "
        f"pnl={finished['pnl_units']:+.1f}u ({finished['pnl_pct']:+.2f}%)",
        flush=True,
    )
    active_pick = None


def _update_active_pick_locked(now: str):
    """
    Chọn 1 bàn ưu tiên vừa mới xong 31-45 với độ chính xác cao & gấp thếp 4 tay đạt chuẩn,
    rồi theo dõi xuyên suốt tới cuối bàn (xào bài mới) mới chốt LÃI/LỖ lưu vào lịch sử.
    """
    global active_pick, pick_seq_counter

    live_uids = {_shoe_uid(t, s) for t, s in active_shoes.items()}
    traded_shoe_uids.intersection_update(live_uids)

    if active_pick is not None:
        tname = active_pick["table_name"]
        state = active_shoes.get(tname)
        if not state or _shoe_uid(tname, state) != active_pick["shoe_uid"]:
            _finalize_active_pick_locked(now)
        else:
            step = active_pick["step"]
            pnl = active_pick["pnl_units"]
            for p in state["predictions"]:
                if p["round"] <= active_pick["last_processed_round"]:
                    continue
                if p["round"] < active_pick["entry_round"]:
                    active_pick["last_processed_round"] = p["round"]
                    continue

                active_pick["tracking_predictions"].append(p)
                active_pick["last_processed_round"] = p["round"]
                active_pick["updated_at"] = now

                if active_pick["bet_status"] == "trading":
                    step, pnl, trade, s_status = _step_martingale(step, pnl, p)
                    active_pick["trades"].append(trade)
                    active_pick["step"] = step
                    active_pick["pnl_units"] = round(pnl, 2)
                    active_pick["pnl_pct"] = round((pnl / BANKROLL_UNITS) * 100.0, 2)
                    if s_status != "trading":
                        active_pick["bet_status"] = s_status
                        active_pick["bet_stop_round"] = p["round"]
                        active_pick["status"] = s_status

            active_pick["current_round"] = len(state["raw_result"])
            active_pick["watching_prediction"] = state["next_prediction"]
            nd = state.get("next_detail")
            _, active_pick["next_bet"], active_pick["bet_signal"] = _make_bet_signal(
                active_pick["bet_status"], nd, active_pick["step"]
            )

    if active_pick is None:
        best_candidate = None
        best_key = None
        for tname, state in active_shoes.items():
            hand_count = len(state["raw_result"])
            if not (EVAL_END_HAND <= hand_count <= MAX_ENTRY_HAND):
                continue
            uid = _shoe_uid(tname, state)
            if uid in traded_shoe_uids:
                continue
            if state["next_prediction"] is None:
                continue
            strat = _compute_strategy(state["raw_result"], state["predictions"], state["next_prediction"])
            ew = strat["eval_window"]
            if not ew["qualified"]:
                continue
            fresh_tier = 1 if hand_count <= EVAL_END_HAND + 1 else 0
            sweet_rb = 1 if ew["roads_b_pct"] < 52.0 else 0
            sweet_wr = 1 if 64.0 <= ew["win_rate"] < 70.0 else 0
            rank_key = (fresh_tier, sweet_rb, sweet_wr, -ew["max_lose_streak"], ew["win_rate"], -hand_count)
            if best_key is None or rank_key > best_key:
                best_key = rank_key
                best_candidate = (tname, state, uid, ew)

        if best_candidate is not None:
            tname, state, uid, ew = best_candidate
            hand_count = len(state["raw_result"])
            pick_seq_counter += 1
            traded_shoe_uids.add(uid)
            nd = state.get("next_detail")
            _, init_next_bet, init_bet_signal = _make_bet_signal("trading", nd, 0)
            active_pick = {
                "pick_seq": pick_seq_counter,
                "table_name": tname,
                "shoe_uid": uid,
                "picked_at": now,
                "updated_at": now,
                "entry_round": hand_count + 1,
                "bet_stop_round": None,
                "current_round": hand_count,
                "last_processed_round": hand_count,
                "status": "trading",
                "bet_status": "trading",
                "bankroll_units": BANKROLL_UNITS,
                "take_profit_pct": TAKE_PROFIT_PCT,
                "pnl_units": 0.0,
                "pnl_pct": 0.0,
                "step": 0,
                "eval_window": ew,
                "trades": [],
                "tracking_predictions": [],
                "watching_prediction": state["next_prediction"],
                "next_bet": init_next_bet,
                "bet_signal": init_bet_signal,
            }
            print(
                f"🎯 Chọn 1 bàn tốt nhất: {tname} | ván {hand_count} (31-45 win_rate={ew['win_rate']}%, "
                f"mst={ew['max_lose_streak']}) | theo tới hết bàn",
                flush=True,
            )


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
    nd = shoe_state.get("next_detail") or (predict_details(raw) if hand_count >= WARMUP_HANDS else None)
    strategy = _compute_strategy(raw, preds, shoe_state["next_prediction"], nd)
    return {
        "table_name": table_name,
        "status": status,
        "hand_count": hand_count,
        "warmup_hands": WARMUP_HANDS,
        "remaining_to_predict": max(0, WARMUP_HANDS - hand_count),
        "result": raw,
        "next_round": hand_count + 1,
        "next_prediction": shoe_state["next_prediction"],
        "prediction_detail": nd,
        "stats": _calc_stats(preds),
        "strategy": strategy,
        "derived_roads": build_derived_roads(raw),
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


@app.route("/ui", methods=["GET"])
@app.route("/dashboard", methods=["GET"])
def serve_dashboard():
    """Giao diện web theo dõi bàn tốt nhất và vào cược"""
    return send_from_directory(os.path.dirname(os.path.abspath(__file__)), "dashboard.html")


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


@app.route("/bcr/signals", methods=["GET"])
def api_signals():
    """Lọc nhanh các bàn đạt chuẩn 31-45 để vào lệnh (>= ván 46) hoặc đã chốt lời"""
    data = fetch_data_with_cache()
    if data is None and not active_shoes:
        return jsonify({"error": "Không thể tải dữ liệu"}), 500

    with data_lock:
        formatted = [
            _format_table_prediction(t, state)
            for t, state in active_shoes.items()
        ]

    active_signals = [
        x for x in formatted
        if x["strategy"]["should_bet"] or x["strategy"]["phase"] in ("take_profit", "stop_loss")
    ]
    active_signals.sort(
        key=lambda x: (
            0 if x["strategy"]["should_bet"] else 1,
            -x["strategy"]["eval_window"]["win_rate"]
        )
    )
    return jsonify({
        "success": True,
        "lastUpdate": _utc_now_str(),
        "totalSignals": len(active_signals),
        "bettingNow": sum(1 for x in active_signals if x["strategy"]["should_bet"]),
        "data": active_signals
    })


def _pick_summary(items: list) -> dict:
    tp = sum(1 for x in items if x.get("status") == "take_profit")
    sl = sum(1 for x in items if x.get("status") == "stop_loss")
    se = sum(1 for x in items if x.get("status") == "shoe_ended")
    profits = sum(1 for x in items if x.get("pnl_units", 0) > 0)
    losses = sum(1 for x in items if x.get("pnl_units", 0) < 0)
    net = round(sum(x.get("pnl_units", 0) for x in items), 2)
    return {
        "total_picks": len(items),
        "profit_picks": profits,
        "loss_picks": losses,
        "take_profits": tp,
        "stop_losses": sl,
        "shoe_ended": se,
        "tp_rate_pct": round((profits / len(items)) * 100, 2) if items else 0.0,
        "total_pnl_units": net,
    }


@app.route("/bcr/best", methods=["GET"])
def api_best_pick():
    """Chọn duy nhất 1 bàn có tỉ lệ đúng 31-45 cao nhất để theo dõi chốt lời 30%"""
    data = fetch_data_with_cache()
    if data is None and not active_shoes:
        return jsonify({"error": "Không thể tải dữ liệu"}), 500

    with data_lock:
        current = dict(active_pick) if active_pick else None
        if current:
            current["trades"] = list(current["trades"])
            current["tracking_predictions"] = list(current["tracking_predictions"])
            pick_state = active_shoes.get(current["table_name"])
            if pick_state:
                current["raw_result"] = pick_state["raw_result"]
                current["derived_roads"] = build_derived_roads(pick_state["raw_result"])
        hist = list(pick_history)

        waiting_top = []
        if current is None:
            for tname, state in active_shoes.items():
                hc = len(state["raw_result"])
                if WARMUP_HANDS < hc < EVAL_END_HAND:
                    st = _compute_strategy(state["raw_result"], state["predictions"], state["next_prediction"])
                    waiting_top.append({
                        "table_name": tname,
                        "hand_count": hc,
                        "win_rate_so_far": st["eval_window"]["win_rate"],
                        "r1_chop_6": st["eval_window"]["r1_chop_6"],
                        "max_lose_streak": st["eval_window"]["max_lose_streak"],
                    })
            waiting_top.sort(key=lambda x: (-x["win_rate_so_far"], x["max_lose_streak"], -x["hand_count"]))

    return jsonify({
        "success": True,
        "lastUpdate": _utc_now_str(),
        "active_pick": current,
        "waiting_top_candidates": waiting_top[:3],
        "summary": _pick_summary(hist),
        "recent_picks": hist[:10],
    })


@app.route("/bcr/best/history", methods=["GET"])
def api_best_history():
    """Lịch sử toàn bộ các lần đã chọn 1 bàn tốt nhất và kết quả chốt lời/cắt lỗ"""
    limit = request.args.get("limit", default=50, type=int)
    limit = max(1, min(limit, HISTORY_MAX_ITEMS))
    with data_lock:
        hist = list(pick_history)
    return jsonify({
        "success": True,
        "summary": _pick_summary(hist),
        "total": len(hist[:limit]),
        "data": hist[:limit],
    })


@app.route("/bcr/roads", methods=["GET"])
def api_roads_all():
    """Trả về 3 bảng cầu phụ (Big Eye Boy, Small Road, Cockroach Pig) và chỉ số ổn định"""
    raw_param = request.args.get("raw")
    if raw_param is not None:
        return jsonify({"success": True, "data": build_derived_roads(raw_param)})

    data = fetch_data_with_cache()
    if data is None and not active_shoes:
        return jsonify({"error": "Không thể tải dữ liệu"}), 500

    with data_lock:
        rows = [
            {"table_name": t, "hand_count": len(s["raw_result"]), **build_derived_roads(s["raw_result"])}
            for t, s in active_shoes.items()
        ]
    return jsonify({"success": True, "lastUpdate": _utc_now_str(), "total": len(rows), "data": rows})


@app.route("/bcr/roads/<room_id>", methods=["GET"])
def api_roads_room(room_id):
    """3 bảng cầu phụ và chỉ số ổn định của riêng 1 phòng"""
    fetch_data_with_cache()
    with data_lock:
        state = active_shoes.get(room_id)
        if not state:
            return jsonify({"error": f"Không tìm thấy phòng {room_id}"}), 404
        payload = {"table_name": room_id, "hand_count": len(state["raw_result"]), **build_derived_roads(state["raw_result"])}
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
