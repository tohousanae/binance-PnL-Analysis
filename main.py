import csv
import hashlib
import hmac
import json
import os
import re
import shutil
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
from collections import defaultdict
from datetime import datetime, timedelta

# ==========================================
# 1. 預設設定與檔案路徑（個人化設定建議直接寫在 secrets.json，日後更新 main.py 免改程式碼）
# ==========================================
SECRETS_FILE = "secrets.json"
CONFIG_FILE = "config.json"
SECRETS_EXAMPLE_FILE = "secrets.example.json"
IMPORT_FOLDER = "import"
EXPORT_FOLDER = "export"

# 預設開關（若 secrets.json 或 config.json 有設定，將優先採用設定檔的值）
USE_BINANCE_API = False
ONLY_ACTIVE_COINS = True

# 抓不到幣安即時行情（離線／逾時）時的備援預設價格（USD）
FALLBACK_PRICES = {
    "ETH": 1690.21,
    "BTC": 85000.0,
    "BNB": 600.0,
    "XRP": 1.5,
}

# 選填：C2C / 刷卡買幣（流水僅顯示單邊入帳）的實際花費 USD 成本對照表
FIAT_BUY_COST_OVERRIDES = {}

# 選填：交易機器人（如現貨網格、再平衡機器人）或無憑證鏈上質押鎖倉數量補充（因幣安現貨 API 不含策略機器人獨立錢包）
BOT_OR_EXTRA_HOLDINGS = {}

# 純依 CSV 計算時可設為 None；若啟用 API 或手動快照，會自動做全幣種校準與理財鎖倉拆分
MANUAL_WALLET_SNAPSHOT = None
MANUAL_OPEN_DUAL_HOLDINGS = {}

STABLECOINS = {"USDT", "USDC", "FDUSD", "BUSD", "TUSD", "DAI", "USDP", "BFUSD", "RWUSD", "USD1", "U"}
FIAT_CURRENCIES = {
    "USD", "EUR", "GBP", "AUD", "BRL", "TRY", "RUB", "UAH", "KZT", "NGN",
    "JPY", "ARS", "MXN", "COP", "PLN", "RON", "CZK", "HUF", "SEK", "AED", "SAR", "TWD"
}
LD_TOKEN_ALIASES = {
    "LD1MBBDOGE": "1MBABYDOGE",
}
REAL_LD_COINS = {"LDO"}
TERMINAL_DCI_STATUSES = {"SETTLED", "PURCHASE_FAIL", "REFUNDING", "REFUND_SUCCESS", "CANCELLED", "EXPIRED"}
EMPTY_CSV_PLACEHOLDERS = {
    "", "nan", "none", "null", "-", "--",
    "暂无数据", "暫無數據", "查无资料", "查無資料",
    "no data", "no records", "no record",
}

# 同幣種內部劃轉與賺幣申贖關鍵字（若涉及不同幣種互換如 ETH -> WBETH / BNSOL，程式會自動放行作為 SWAP 繼承成本）
SKIP_PRINCIPAL_KEYWORDS = (
    "Simple Earn Flexible Subscription", "Simple Earn Flexible Redemption",
    "Simple Earn Locked Subscription", "Simple Earn Locked Redemption",
    "Savings purchase", "Savings Redemption", "Staking Purchase", "Staking Redemption",
    "POS savings purchase", "POS savings redemption", "Launchpool Subscription",
    "Launchpool Subscription/Redemption", "RWUSD - Subscription", "RWUSD - Redemption",
    "BFUSD Subscription", "BFUSD Redemption", "Transfer",
    "Inter-Wallet Transfer", "Pre Auth - Cancel",
    "申购", "申購", "赎回", "贖回", "划转", "劃轉",
)

# 質押借幣與槓桿借還本金關鍵字（自動略過本金借還，避免誤算為買入成本）
IGNORE_LOAN_KEYWORDS = (
    "Loan", "Repay", "Borrow", "Margin Loan", "Margin Repay",
    "Isolated Margin Loan", "Isolated Margin Repay",
    "借币", "借幣", "还币", "還幣", "借款", "还款", "還款"
)

# 免費利息、空投、獎勵、返佣、打賞與紅包關鍵字（精確匹配收益與獎勵，避免誤判同幣種質押本金贖回）
REWARD_KEYWORDS = (
    "Interest", "Reward", "Distribution", "Airdrop", "Referral", "Cashback",
    "Launchpool", "Megadrop", "HODLer", "Rebate", "Bonus", "Crypto Box", "Voucher",
    "On-Chain", "Staking Reward", "Gift Card", "Tip",
    "利息", "收益", "分发", "分發", "发放", "發放", "空投", "返佣", "回馈", "回饋",
    "奖励", "獎勵", "红包", "紅包", "链上收益", "鏈上收益", "链上奖励", "鏈上獎勵",
    "质押收益", "質押收益", "质押奖励", "質押獎勵", "礼品卡", "禮品卡", "打赏", "打賞"
)

FEE_KEYWORDS = ("Fee", "Commission", "Margin Interest", "手续费", "手續費", "杠杆利息", "槓桿利息")
DEPOSIT_KEYWORDS = ("Deposit", "充值", "储值", "儲值")
C2C_FIAT_KEYWORDS = ("C2C", "P2P", "Buy Crypto", "Fiat", "法币", "法幣", "买币", "買幣", "快捷买币", "快捷買幣")
WITHDRAW_KEYWORDS = (
    "Withdraw", "Card - Transaction", "Merchant Acquiring", "Binance Pay",
    "提现", "提現", "提领", "提領", "支付"
)
TRADE_LEG_OPS = {
    "Transaction Buy", "Transaction Spend", "Transaction Sold",
    "Transaction Revenue", "Transaction Fee", "Fee",
    "交易买入", "交易買入", "交易花费", "交易花費",
    "交易卖出", "交易賣出", "交易收入", "交易手续费", "交易手續費",
    "手续费", "手續費",
}
FUTURES_KEYWORDS = (
    "futures", "Realized Profit and Loss", "Funding Fee", "Insurance Clear",
    "Insurance Fund", "Futures Referral",
    "合约", "合約", "已实现盈亏", "已實現盈虧", "资金费用", "資金費用", "保险基金", "保險基金"
)
OPTIONS_KEYWORDS = (
    "options", "option", "Exercise", "Premium",
    "期权", "期權", "行权", "行權", "权利金", "權利金"
)


def load_secrets(secrets_path=SECRETS_FILE):
    """
    從獨立設定檔（secrets.json / config.json）或環境變數讀取敏感金鑰與個人化偏好設定，
    讓使用者日後直接覆蓋更新 main.py 時也能保留所有個人設定。
    """
    cfg = {
        "BINANCE_API_KEY": os.getenv("BINANCE_API_KEY", "").strip(),
        "BINANCE_API_SECRET": os.getenv("BINANCE_API_SECRET", "").strip(),
        "USE_BINANCE_API": USE_BINANCE_API,
        "ONLY_ACTIVE_COINS": ONLY_ACTIVE_COINS,
        "FIAT_BUY_COST_OVERRIDES": dict(FIAT_BUY_COST_OVERRIDES),
        "FALLBACK_PRICES": dict(FALLBACK_PRICES),
        "BOT_OR_EXTRA_HOLDINGS": dict(BOT_OR_EXTRA_HOLDINGS),
        "ACCOUNTS": [],
    }

    if not os.path.exists(SECRETS_EXAMPLE_FILE):
        example_data = {
            "BINANCE_API_KEY": "貼上你的主帳戶唯讀 API Key",
            "BINANCE_API_SECRET": "貼上你的主帳戶唯讀 API Secret",
            "USE_BINANCE_API": False,
            "ONLY_ACTIVE_COINS": True,
            "FIAT_BUY_COST_OVERRIDES": {
                "2026-05-01 12:00:00": 300.0
            },
            "FALLBACK_PRICES": {
                "ETH": 1690.21,
                "BTC": 85000.0,
                "BNB": 600.0,
                "XRP": 1.5
            },
            "BOT_OR_EXTRA_HOLDINGS": {},
            "ACCOUNTS": [
                {
                    "name": "子帳戶1（選填，無子帳戶可留空陣列 []）",
                    "api_key": "貼上子帳戶唯讀 API Key",
                    "api_secret": "貼上子帳戶唯讀 API Secret",
                    "enabled": False,
                }
            ],
        }
        try:
            with open(SECRETS_EXAMPLE_FILE, "w", encoding="utf-8") as f:
                json.dump(example_data, f, ensure_ascii=False, indent=2)
        except Exception:
            pass

    for cfg_path in (CONFIG_FILE, secrets_path):
        if not os.path.exists(cfg_path):
            continue
        try:
            with open(cfg_path, "r", encoding="utf-8-sig") as f:
                data = json.load(f)
            if not isinstance(data, dict):
                continue
            key_val = str(data.get("BINANCE_API_KEY", "")).strip()
            sec_val = str(data.get("BINANCE_API_SECRET", "")).strip()
            if key_val and key_val.isascii() and "貼上" not in key_val:
                cfg["BINANCE_API_KEY"] = key_val
            if sec_val and sec_val.isascii() and "貼上" not in sec_val:
                cfg["BINANCE_API_SECRET"] = sec_val
            if "USE_BINANCE_API" in data:
                cfg["USE_BINANCE_API"] = bool(data["USE_BINANCE_API"])
            if "ONLY_ACTIVE_COINS" in data:
                cfg["ONLY_ACTIVE_COINS"] = bool(data["ONLY_ACTIVE_COINS"])
            if isinstance(data.get("FIAT_BUY_COST_OVERRIDES"), dict):
                for k, v in data["FIAT_BUY_COST_OVERRIDES"].items():
                    try:
                        cfg["FIAT_BUY_COST_OVERRIDES"][normalize_dt(k)] = float(v)
                    except (TypeError, ValueError):
                        pass
            if isinstance(data.get("FALLBACK_PRICES"), dict):
                for k, v in data["FALLBACK_PRICES"].items():
                    try:
                        cfg["FALLBACK_PRICES"][str(k).upper()] = float(v)
                    except (TypeError, ValueError):
                        pass
            if isinstance(data.get("BOT_OR_EXTRA_HOLDINGS"), dict):
                for k, v in data["BOT_OR_EXTRA_HOLDINGS"].items():
                    try:
                        val = float(v)
                        if val > 0:
                            cfg["BOT_OR_EXTRA_HOLDINGS"][str(k).upper()] = val
                    except (TypeError, ValueError):
                        pass
            raw_accounts = data.get("ACCOUNTS", [])
            if isinstance(raw_accounts, list):
                cfg["ACCOUNTS"] = raw_accounts
        except Exception as exc:
            print(f"[警告] 讀取 {cfg_path} 失敗：{exc}")

    # 整理有效且不重複的帳戶清單（相容舊版單一 Key 與新版 ACCOUNTS 多帳戶）
    resolved_accounts = []
    seen_keys = set()

    if cfg["BINANCE_API_KEY"] and cfg["BINANCE_API_SECRET"]:
        seen_keys.add(cfg["BINANCE_API_KEY"])
        resolved_accounts.append({
            "name": "主帳戶",
            "api_key": cfg["BINANCE_API_KEY"],
            "api_secret": cfg["BINANCE_API_SECRET"],
        })

    for idx, acc in enumerate(cfg["ACCOUNTS"], start=1):
        if not isinstance(acc, dict):
            continue
        if acc.get("enabled", True) is False:
            continue
        acc_name = str(acc.get("name") or f"帳戶{idx}").strip()
        ak = str(acc.get("api_key") or acc.get("BINANCE_API_KEY") or "").strip()
        sk = str(acc.get("api_secret") or acc.get("BINANCE_API_SECRET") or "").strip()
        if not ak or not sk or "貼上" in ak or "貼上" in sk:
            continue
        if not (ak.isascii() and sk.isascii()):
            print(f"[提示] 「{acc_name}」的 API Key 包含非英數字元（可能為預設中文說明），已略過。")
            continue
        if ak in seen_keys:
            continue
        seen_keys.add(ak)
        resolved_accounts.append({
            "name": acc_name,
            "api_key": ak,
            "api_secret": sk,
        })

    cfg["RESOLVED_ACCOUNTS"] = resolved_accounts
    return cfg


def parse_amt_coin(text):
    if text is None:
        return 0.0, ""
    s = str(text).strip().replace(",", "")
    if not s or s.lower() == "nan":
        return 0.0, ""
    m = re.match(r"^([+-]?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)\s*([A-Za-z0-9_]+)$", s)
    if not m:
        return 0.0, ""
    return float(m.group(1)), m.group(2).upper()


def parse_number(text):
    if text is None:
        return None
    s = str(text).strip().replace(",", "")
    if not s or s.lower() == "nan":
        return None
    m = re.search(r"([+-]?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)", s)
    return float(m.group(1)) if m else None


def parse_apr_pct(raw_val, from_api=False):
    if raw_val is None:
        return None
    s = str(raw_val).strip().replace(",", "")
    if not s or s.lower() == "nan":
        return None
    has_pct = "%" in s
    s_num = s.replace("%", "").strip()
    try:
        val = float(s_num)
    except ValueError:
        return None
    if has_pct:
        return val
    if not from_api and val > 5.0:
        return val
    return val * 100.0


def format_coin_amt(amt, coin):
    if coin in STABLECOINS:
        return f"{amt:.4f} {coin}"
    return f"{amt:.6f} {coin}"


def format_usd_price(val):
    """針對一般幣種顯示 2 位小數；針對單價低於 0.01 USD 的低價幣（如 PEPE、BTTC）自動保留有效小數位數。"""
    v = float(val or 0.0)
    if v <= 0:
        return "0.00"
    if v < 0.01:
        s = f"{v:.8f}".rstrip("0").rstrip(".")
        return s if s else "0.00"
    return f"{v:,.2f}"


def calc_dual_estimated_payouts(order):
    sub_amt = float(order.get("sub_amt") or 0.0)
    sub_coin = str(order.get("sub_coin") or "").upper()
    target_p = float(order.get("target_p") or 0.0)
    dur = int(order.get("duration") or 0)
    apr_pct = order.get("apr_pct")
    order_type = order.get("order_type", "")
    product = str(order.get("product") or "")
    exe_coin = str(order.get("exe_coin") or "").upper()

    if not exe_coin and "/" in product:
        parts = product.split("/")
        if len(parts) == 2:
            base_c, quote_c = parts[0].upper(), parts[1].upper()
            exe_coin = base_c if order_type == "Buy Low" else quote_c

    if sub_amt <= 0 or not sub_coin or dur <= 0 or apr_pct is None:
        return None, None

    total_sub_return = sub_amt * (1.0 + (float(apr_pct) / 100.0) * (dur / 365.0))
    unexercised_str = format_coin_amt(total_sub_return, sub_coin)

    if target_p <= 0 or not exe_coin:
        return None, unexercised_str

    if order_type == "Buy Low":
        exercised_amt = total_sub_return / target_p
    else:
        exercised_amt = total_sub_return * target_p

    exercised_str = format_coin_amt(exercised_amt, exe_coin)
    return exercised_str, unexercised_str


def detect_header_tz_offset(fieldnames, target_offset=8):
    if not fieldnames:
        return 0
    for col in fieldnames:
        c_low = str(col or "").strip().lower()
        if any(k in c_low for k in ("time", "时间", "時間", "date", "日期")):
            if "utc" in c_low and "utc+" not in c_low and "utc-" not in c_low:
                return target_offset
    return 0


def normalize_dt(dt_str, offset_hours=0):
    if not dt_str:
        return ""
    s = str(dt_str).strip()
    if s.endswith("Z"):
        s = s[:-1].strip()
    s = s.replace("T", " ").replace("/", "-")
    m = re.match(
        r"^(\d{4})-(\d{1,2})-(\d{1,2})(?:\s+(\d{1,2}):(\d{1,2})(?::(\d{1,2}))?(?:\.\d+)?)?$",
        s,
    )
    if m:
        y, mo, d = int(m.group(1)), int(m.group(2)), int(m.group(3))
        hh = int(m.group(4)) if m.group(4) is not None else 0
        mm = int(m.group(5)) if m.group(5) is not None else 0
        ss = int(m.group(6)) if m.group(6) is not None else 0
        dt_obj = datetime(y, mo, d, hh, mm, ss)
        if offset_hours:
            dt_obj += timedelta(hours=offset_hours)
        return dt_obj.strftime("%Y-%m-%d %H:%M:%S")
    if len(s) == 16:
        s += ":00"
    return s


def parse_dt_safe(dt_str):
    try:
        return datetime.strptime(str(dt_str)[:19], "%Y-%m-%d %H:%M:%S")
    except Exception:
        return None


def calc_duration_days(sub_dt, settle_dt):
    if not sub_dt or not settle_dt or "推算" in str(sub_dt):
        return 0
    dt1 = parse_dt_safe(sub_dt)
    dt2 = parse_dt_safe(settle_dt)
    if dt1 is None or dt2 is None or dt2 <= dt1:
        return 0
    return max(1, int(round((dt2 - dt1).total_seconds() / 86400.0)))


def normalize_pair(pair_str):
    return re.sub(r"\s+", "", str(pair_str or "")).replace("-", "/").upper()


def normalize_account_category(acc_raw):
    s = str(acc_raw or "").strip().lower()
    if not s:
        return ""
    if any(k in s for k in ("spot", "现货", "現貨")):
        return "SPOT"
    if any(k in s for k in ("funding", "资金", "資金")):
        return "FUNDING"
    if any(k in s for k in ("earn", "理财", "理財", "savings", "staking", "pool")):
        return "EARN"
    if any(k in s for k in ("futures", "合约", "合約", "usd-m", "usds-m", "coin-m")):
        return "FUTURES"
    if any(k in s for k in ("options", "option", "期权", "期權")):
        return "OPTIONS"
    if any(k in s for k in ("strategy", "策略", "网格", "網格", "bot", "机器人", "機器人")):
        return "STRATEGY"
    if any(k in s for k in ("margin", "杠杆", "槓桿")):
        return "MARGIN"
    if any(k in s for k in ("sub", "子账户", "子帳戶")):
        return "SUBACCOUNT"
    return s


def ts_ms_to_local_str(ms_val):
    if not ms_val:
        return ""
    try:
        return datetime.fromtimestamp(float(ms_val) / 1000.0).strftime("%Y-%m-%d %H:%M:%S")
    except Exception:
        return ""


def get_col_value(row, candidates, fallback_idx=None):
    for key in candidates:
        if key in row and row[key] is not None:
            return str(row[key]).strip()
    cleaned_map = {str(k).strip(): v for k, v in row.items() if k is not None}
    for key in candidates:
        if key in cleaned_map and cleaned_map[key] is not None:
            return str(cleaned_map[key]).strip()
    if fallback_idx is not None:
        vals = list(row.values())
        if len(vals) > fallback_idx and vals[fallback_idx] is not None:
            return str(vals[fallback_idx]).strip()
    return ""


def is_meaningful_csv_row(row_dict):
    non_empty = 0
    for v in row_dict.values():
        if v is None:
            continue
        if str(v).strip().lower() not in EMPTY_CSV_PLACEHOLDERS:
            non_empty += 1
    return non_empty >= 2


def normalize_dual_status(raw_status):
    s = str(raw_status or "").strip()
    low = s.lower()
    if low in {"settled", "已结算", "已結算"}:
        return "Settled"
    if low in {
        "subscribed", "purchase_success", "active",
        "已订阅", "已訂閱", "申购成功", "申購成功", "认购成功", "認購成功", "进行中", "進行中", "持仓中", "持倉中"
    }:
        return "Subscribed"
    return s


def normalize_dual_order_type(raw_type):
    s = str(raw_type or "").strip()
    low = s.lower()
    if any(k in low for k in ("buy low", "buy_low", "低买", "低買")):
        return "Buy Low"
    if any(k in low for k in ("sell high", "sell_high", "高卖", "高賣")):
        return "Sell High"
    return s


def auto_discover_files(base_dir=IMPORT_FOLDER):
    """
    自動掃描 import 資料夾（及其子目錄）下的新 CSV / ZIP 檔（支援簡中／繁中／英文），
    涵蓋交易流水、雙幣投資（含雙幣投資 RFQ）、折扣購買（折價買幣）與鏈上收益。
    """
    os.makedirs(base_dir, exist_ok=True)
    extract_root = os.path.join(base_dir, "_auto_extracted")
    os.makedirs(extract_root, exist_ok=True)

    for root, _, files in os.walk(base_dir):
        if os.path.abspath(root).startswith(os.path.abspath(extract_root)):
            continue
        for fn in files:
            if fn.lower().endswith(".zip"):
                zp = os.path.join(root, fn)
                zip_mtime = os.path.getmtime(zp)
                safe_zip_dir = re.sub(r'[\\/:*?"<>|]+', "_", os.path.splitext(fn)[0])
                target_dir = os.path.join(extract_root, safe_zip_dir)
                meta_file = os.path.join(target_dir, ".zip_meta.json")

                need_extract = True
                if os.path.exists(target_dir) and os.path.exists(meta_file):
                    try:
                        with open(meta_file, "r", encoding="utf-8") as mf:
                            meta = json.load(mf)
                        if abs(float(meta.get("mtime", -1)) - zip_mtime) < 1e-3:
                            need_extract = False
                    except Exception:
                        need_extract = True

                if need_extract:
                    try:
                        if os.path.exists(target_dir):
                            shutil.rmtree(target_dir, ignore_errors=True)
                        with zipfile.ZipFile(zp, "r") as zf:
                            os.makedirs(target_dir, exist_ok=True)
                            for idx, member in enumerate(zf.infolist()):
                                if member.is_dir():
                                    continue
                                inner_name = os.path.basename(member.filename)
                                if not inner_name.lower().endswith(".csv"):
                                    continue
                                safe_name = re.sub(r'[\\/:*?"<>|]+', "_", inner_name)
                                out_path = os.path.join(target_dir, f"{idx:03d}_{safe_name}")
                                with open(out_path, "wb") as out_f:
                                    out_f.write(zf.read(member))
                        with open(meta_file, "w", encoding="utf-8") as mf:
                            json.dump({"mtime": zip_mtime, "source": fn}, mf)
                    except Exception:
                        pass

    tx_files, dual_files, discount_files, onchain_files = [], [], [], []
    for root, _, files in os.walk(base_dir):
        for fn in files:
            if not fn.lower().endswith(".csv"):
                continue
            fp = os.path.join(root, fn)
            low_name = fn.lower()
            try:
                with open(fp, mode="r", encoding="utf-8-sig") as f:
                    header_line = f.readline()
            except Exception:
                continue

            low_header = header_line.lower()

            # 優先偵測具備「敲出價」特徵的折扣購買報表，避免被一般雙幣表頭誤判
            is_disc_name = any(k in low_name for k in ("折价", "折價", "折扣", "discount", "accumulator"))
            is_disc_header = (
                any(k in low_header for k in ("目标买入价", "目標買入價", "target buy price", "strike price"))
                and any(k in low_header for k in ("敲出价", "敲出價", "門檻價", "门槛价", "knock-out price", "knockout price"))
            )

            is_dual_name = any(k in low_name for k in ("双币", "雙幣", "dual"))
            is_dual_header = (
                any(k in low_header for k in ("订单类型", "訂單類型", "order type"))
                and any(k in low_header for k in ("目标价", "目標價", "target price", "strike price"))
            )

            is_onchain_name = any(k in low_name for k in ("链上", "鏈上", "on-chain", "onchain", "staking"))
            is_onchain_header = (
                any(k in low_header for k in ("质押", "質押", "staking", "protocol", "协议", "協議"))
                and any(k in low_header for k in ("apr", "年化", "reward", "收益", "奖励", "獎勵"))
                and not any(k in low_header for k in ("change", "变更", "變更", "变化", "變化", "变动", "變動"))
            )

            is_tx_name = any(
                k in low_name
                for k in ("交易流水", "资金流水", "資金流水", "流水明细", "流水明細", "交易记录", "交易記錄", "transaction", "ledger", "statement")
            )
            is_tx_header = (
                any(k in low_header for k in ("utc_time", "时间", "時間", "time"))
                and any(k in low_header for k in ("change", "变更", "變更", "变化", "變化", "变动", "變動"))
            )

            if is_disc_name or is_disc_header:
                discount_files.append(fp)
            elif is_dual_name or is_dual_header:
                dual_files.append(fp)
            elif is_onchain_name or is_onchain_header:
                onchain_files.append(fp)
            elif is_tx_name or is_tx_header:
                tx_files.append(fp)

    tx_files.sort(key=lambda p: os.path.getmtime(p), reverse=True)
    dual_files.sort(key=lambda p: os.path.getmtime(p), reverse=True)
    discount_files.sort(key=lambda p: os.path.getmtime(p), reverse=True)
    onchain_files.sort(key=lambda p: os.path.getmtime(p), reverse=True)
    return tx_files, dual_files, discount_files, onchain_files


def fetch_prices(fallback_prices=None):
    fb = fallback_prices if fallback_prices is not None else FALLBACK_PRICES
    prices = {coin: 1.0 for coin in STABLECOINS}
    price_sources = {coin: "穩定幣錨定(1.0)" for coin in STABLECOINS}
    try:
        req = urllib.request.Request(
            "https://api.binance.com/api/v3/ticker/price",
            headers={"User-Agent": "Mozilla/5.0"}
        )
        with urllib.request.urlopen(req, timeout=5) as resp:
            data = json.loads(resp.read().decode("utf-8"))
            usdt_map = {}
            usdc_map = {}
            for item in data:
                sym = str(item.get("symbol", "")).upper()
                try:
                    p_val = float(item["price"])
                except (KeyError, TypeError, ValueError):
                    continue
                if sym.endswith("USDT") and len(sym) > 4:
                    usdt_map[sym[:-4]] = p_val
                elif sym.endswith("USDC") and len(sym) > 4:
                    usdc_map[sym[:-4]] = p_val

            for coin, p_val in usdt_map.items():
                if coin not in STABLECOINS:
                    prices[coin] = p_val
                    price_sources[coin] = "USDT"

            for coin, p_val in usdc_map.items():
                if coin not in STABLECOINS and coin not in prices:
                    prices[coin] = p_val
                    price_sources[coin] = "USDC"
    except Exception:
        for coin, p_val in fb.items():
            coin_upper = str(coin).upper()
            if coin_upper not in prices:
                prices[coin_upper] = float(p_val)
                price_sources[coin_upper] = "備援預設值"
    return prices, price_sources


def binance_signed_get(path, params=None, api_key="", api_secret="", base_url="https://api.binance.com"):
    if not (str(api_key).isascii() and str(api_secret).isascii()):
        raise RuntimeError("API Key 或 Secret 包含非英數字元（可能誤填中文說明文字）")
    query = dict(params or {})
    query["recvWindow"] = 10000
    query["timestamp"] = int(time.time() * 1000)
    qs = urllib.parse.urlencode(query)
    sig = hmac.new(api_secret.encode("utf-8"), qs.encode("utf-8"), hashlib.sha256).hexdigest()
    url = f"{base_url}{path}?{qs}&signature={sig}"
    req = urllib.request.Request(url, headers={"X-MBX-APIKEY": api_key, "User-Agent": "Mozilla/5.0"})
    try:
        with urllib.request.urlopen(req, timeout=8) as resp:
            return json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as e:
        err_body = e.read().decode("utf-8", errors="ignore")
        raise RuntimeError(f"HTTP {e.code}: {err_body}") from e


def resolve_ld_token(asset, known_coins=None):
    c = str(asset).upper()
    if c in LD_TOKEN_ALIASES:
        return LD_TOKEN_ALIASES[c], True
    if c.startswith("LD") and len(c) > 2 and c not in REAL_LD_COINS:
        base = c[2:]
        if base in STABLECOINS or (known_coins and base in known_coins):
            return base, True
    return c, False


def fetch_single_account_snapshot(account_name, api_key, api_secret, known_coins=None):
    """
    透過幣安唯讀 API 讀取單一帳戶全錢包餘額與進行中理財／衍生品倉位：
    1. 現貨帳戶（Spot）
    2. 資金帳戶（Funding）
    3. 賺幣活期（Simple Earn Flexible）與賺幣定期（Simple Earn Locked）
    4. 鏈上收益／DeFi 質押（On-Chain Yields / Staking）
    5. 進行中雙幣投資 ＆ 雙幣投資 RFQ（Dual Investment & RFQ）
    6. 進行中折扣購買（Discount Buy / Accumulator）
    7. 槓桿帳戶淨資產（Cross Margin & Isolated Margin Net Equity，自動扣除借入本金與應計利息）
    8. 合約帳戶（U本位 & 幣本位 Futures）與歐式期權（Options）
    """
    known = set(known_coins or set()) | STABLECOINS
    snap = defaultdict(float)
    open_dual = defaultdict(float)
    api_dual_orders = []
    api_discount_orders = []
    futures_wallet = defaultdict(lambda: {"balance": 0.0, "unrealized_pnl": 0.0})
    options_wallet = defaultdict(lambda: {"equity": 0.0, "unrealized_pnl": 0.0})
    margin_debt = defaultdict(float)

    # 1. 現貨帳戶
    acct = binance_signed_get("/api/v3/account", {}, api_key, api_secret)
    spot_raw = {}
    for b in acct.get("balances", []):
        coin = str(b.get("asset", "")).upper()
        amt = float(b.get("free", 0.0)) + float(b.get("locked", 0.0))
        if amt > 0:
            spot_raw[coin] = amt

    # 2. 資金帳戶
    try:
        funding = binance_signed_get("/sapi/v1/asset/get-funding-asset", {"needBtcValuation": "false"}, api_key, api_secret)
        for item in funding:
            coin = str(item.get("asset", "")).upper()
            amt = float(item.get("free", 0.0)) + float(item.get("locked", 0.0)) + float(item.get("freeze", 0.0))
            if amt > 0:
                snap[coin] += amt
    except Exception:
        pass

    # 3. 賺幣活期（Simple Earn Flexible）
    flex_ok = False
    flex_count = 0
    try:
        page = 1
        while True:
            flex = binance_signed_get(
                "/sapi/v1/simple-earn/flexible/position",
                {"size": 100, "current": page},
                api_key,
                api_secret,
            )
            rows = flex.get("rows", [])
            for item in rows:
                coin = str(item.get("asset", "")).upper()
                amt = float(item.get("totalAmount", 0.0))
                if coin and amt > 0:
                    snap[coin] += amt
                    known.add(coin)
                    flex_count += 1
            if len(rows) < 100:
                break
            page += 1
        flex_ok = True
    except Exception:
        pass

    # 合併現貨帳戶（若活期 API 已成功讀取，忽略現貨中的 LDxxx 憑證避免重複計算）
    for raw_coin, amt in spot_raw.items():
        mapped_coin, is_ld_receipt = resolve_ld_token(raw_coin, known)
        if is_ld_receipt and flex_ok:
            continue
        snap[mapped_coin] += amt

    # 4. 賺幣定期（Simple Earn Locked）
    locked_count = 0
    seen_pos_ids = set()
    try:
        page = 1
        while True:
            locked = binance_signed_get(
                "/sapi/v1/simple-earn/locked/position",
                {"size": 100, "current": page},
                api_key,
                api_secret,
            )
            rows = locked.get("rows", [])
            for item in rows:
                pos_id = str(item.get("positionId") or "")
                if pos_id:
                    seen_pos_ids.add(pos_id)
                coin = str(item.get("asset", "")).upper()
                amt = float(item.get("amount") or item.get("totalAmount") or 0.0)
                if coin and amt > 0:
                    snap[coin] += amt
                    locked_count += 1
            if len(rows) < 100:
                break
            page += 1
    except Exception:
        pass

    # 4.5 鏈上收益 / DeFi 質押倉位（On-Chain Yields / F_DEFI / L_DEFI）
    onchain_count = 0
    for prod_type in ("F_DEFI", "L_DEFI"):
        try:
            page = 1
            while True:
                st_res = binance_signed_get(
                    "/sapi/v1/staking/position",
                    {"product": prod_type, "size": 100, "current": page},
                    api_key,
                    api_secret,
                )
                slist = st_res if isinstance(st_res, list) else (st_res.get("rows") or st_res.get("list") or [])
                for item in slist:
                    pos_id = str(item.get("positionId") or "")
                    if pos_id and pos_id in seen_pos_ids:
                        continue
                    if pos_id:
                        seen_pos_ids.add(pos_id)
                    coin = str(item.get("asset", "")).upper()
                    amt = float(item.get("amount") or item.get("totalAmount") or 0.0)
                    if coin and amt > 0:
                        snap[coin] += amt
                        onchain_count += 1
                if len(slist) < 100:
                    break
                page += 1
        except Exception:
            pass

    # 5. 進行中雙幣投資 ＆ 雙幣投資 RFQ（purchaseStatus 為 PURCHASE_SUCCESS 等未結算狀態）
    dci_api_ok = False
    dci_err_msg = ""
    try:
        page = 1
        while True:
            dci = binance_signed_get(
                "/sapi/v1/dci/product/positions",
                {"pageSize": 100, "pageIndex": page},
                api_key,
                api_secret,
            )
            plist = dci.get("list", [])
            for pos in plist:
                p_status = str(pos.get("purchaseStatus") or pos.get("status") or "").upper()
                if p_status in TERMINAL_DCI_STATUSES:
                    continue
                inv_coin = str(pos.get("investCoin", "")).upper()
                exe_coin = str(pos.get("exercisedCoin", "")).upper()
                amt = float(pos.get("subscriptionAmount", 0.0))
                strike_p = float(pos.get("strikePrice", 0.0))
                opt_type = str(pos.get("optionType", "")).upper()
                raw_sub_ts = pos.get("createTimestamp") or pos.get("subscribeTime") or pos.get("purchaseTime")
                sub_dt = ts_ms_to_local_str(raw_sub_ts)
                settle_dt = ts_ms_to_local_str(pos.get("settleDate"))
                dur_days = int(parse_number(pos.get("duration")) or 0)
                apr_pct = parse_apr_pct(pos.get("apr"), from_api=True)

                if opt_type == "PUT" or (not opt_type and inv_coin in STABLECOINS):
                    order_type = "Buy Low"
                    product = f"{exe_coin}/{inv_coin}" if exe_coin else inv_coin
                else:
                    order_type = "Sell High"
                    product = f"{inv_coin}/{exe_coin}" if exe_coin else inv_coin

                if inv_coin and amt > 0:
                    open_dual[inv_coin] += amt
                    snap[inv_coin] += amt
                    api_dual_orders.append({
                        "account": account_name,
                        "product": product,
                        "order_type": order_type,
                        "sub_dt": sub_dt,
                        "settle_dt": settle_dt,
                        "duration": dur_days,
                        "apr_pct": apr_pct,
                        "sub_amt": amt,
                        "sub_coin": inv_coin,
                        "exe_coin": exe_coin,
                        "target_p": strike_p,
                    })
            if len(plist) < 100:
                break
            page += 1
        dci_api_ok = True
    except Exception as exc:
        dci_err_msg = str(exc)

    # 5.5 進行中折扣購買（Discount Buy / Accumulator）
    acc_api_ok = False
    try:
        page = 1
        while True:
            acc_res = binance_signed_get(
                "/sapi/v1/accumulator/product/position/list",
                {"pageSize": 100, "pageIndex": page},
                api_key,
                api_secret,
            )
            alist = acc_res.get("list") or acc_res.get("rows") or []
            for pos in alist:
                p_status = str(pos.get("purchaseStatus") or pos.get("status") or "").upper()
                if p_status in TERMINAL_DCI_STATUSES:
                    continue
                inv_coin = str(
                    pos.get("investAsset") or pos.get("investCoin") or pos.get("depositAsset") or ""
                ).upper()
                target_coin = str(
                    pos.get("targetAsset") or pos.get("exercisedCoin") or ""
                ).upper()
                amt = float(
                    pos.get("depositAmount") or pos.get("investAmount") or pos.get("subscriptionAmount") or 0.0
                )
                strike_p = float(pos.get("strikePrice") or 0.0)
                ko_p = float(pos.get("knockoutPrice") or pos.get("knockOutPrice") or 0.0)
                raw_sub_ts = pos.get("createTimestamp") or pos.get("subscribeTime") or pos.get("purchaseTime")
                sub_dt = ts_ms_to_local_str(raw_sub_ts)
                settle_dt = ts_ms_to_local_str(pos.get("settleDate"))
                dur_days = int(parse_number(pos.get("duration")) or 0)
                pair = f"{target_coin}/{inv_coin}" if target_coin and inv_coin else (target_coin or inv_coin)

                if inv_coin and amt > 0:
                    open_dual[inv_coin] += amt
                    snap[inv_coin] += amt
                    api_discount_orders.append({
                        "account": account_name,
                        "pair": pair,
                        "sub_dt": sub_dt,
                        "settle_dt": settle_dt,
                        "duration": dur_days,
                        "sub_amt": amt,
                        "sub_coin": inv_coin,
                        "strike_p": strike_p,
                        "knockout_p": ko_p,
                    })
            if len(alist) < 100:
                break
            page += 1
        acc_api_ok = True
    except Exception:
        pass

    # 6. 槓桿帳戶淨資產（全倉 Cross Margin + 逐倉 Isolated Margin）
    # 僅計入 netAsset > 0 的自有淨權益，自動排除借入本金（borrowed）與未還利息（interest）
    margin_count = 0
    try:
        cm_acct = binance_signed_get("/sapi/v1/margin/account", {}, api_key, api_secret)
        for item in cm_acct.get("userAssets", []):
            coin = str(item.get("asset", "")).upper()
            net_amt = float(item.get("netAsset", 0.0))
            debt_amt = float(item.get("borrowed", 0.0)) + float(item.get("interest", 0.0))
            if coin and net_amt > 1e-12:
                snap[coin] += net_amt
                margin_count += 1
            if coin and debt_amt > 1e-12:
                margin_debt[coin] += debt_amt
    except Exception:
        pass

    try:
        im_acct = binance_signed_get("/sapi/v1/margin/isolated/account", {}, api_key, api_secret)
        for pair_item in im_acct.get("assets", []):
            for side_key in ("baseAsset", "quoteAsset"):
                side_obj = pair_item.get(side_key) or {}
                coin = str(side_obj.get("asset", "")).upper()
                net_amt = float(side_obj.get("netAsset", 0.0))
                debt_amt = float(side_obj.get("borrowed", 0.0)) + float(side_obj.get("interest", 0.0))
                if coin and net_amt > 1e-12:
                    snap[coin] += net_amt
                    margin_count += 1
                if coin and debt_amt > 1e-12:
                    margin_debt[coin] += debt_amt
    except Exception:
        pass

    # 7. 合約帳戶即時餘額與未實現盈虧（U本位 + 幣本位）
    futures_api_ok = False
    try:
        um_balances = binance_signed_get(
            "/fapi/v2/balance", {}, api_key, api_secret, base_url="https://fapi.binance.com"
        )
        if isinstance(um_balances, list):
            for item in um_balances:
                asset = str(item.get("asset", "")).upper()
                bal = float(item.get("balance", 0.0))
                unpnl = float(item.get("crossUnPnl", 0.0))
                if asset and (abs(bal) > 1e-12 or abs(unpnl) > 1e-12):
                    futures_wallet[asset]["balance"] += bal
                    futures_wallet[asset]["unrealized_pnl"] += unpnl
            futures_api_ok = True
    except Exception:
        pass

    try:
        cm_balances = binance_signed_get(
            "/dapi/v1/balance", {}, api_key, api_secret, base_url="https://dapi.binance.com"
        )
        if isinstance(cm_balances, list):
            for item in cm_balances:
                asset = str(item.get("asset", "")).upper()
                bal = float(item.get("balance", 0.0))
                unpnl = float(item.get("crossUnPnl", 0.0))
                if asset and (abs(bal) > 1e-12 or abs(unpnl) > 1e-12):
                    futures_wallet[asset]["balance"] += bal
                    futures_wallet[asset]["unrealized_pnl"] += unpnl
            futures_api_ok = True
    except Exception:
        pass

    # 8. 歐式期權帳戶即時權益與未實現盈虧（Options）
    options_api_ok = False
    try:
        opt_acct = binance_signed_get(
            "/eapi/v1/account", {}, api_key, api_secret, base_url="https://eapi.binance.com"
        )
        for item in opt_acct.get("asset", []):
            asset = str(item.get("asset", "")).upper()
            eq = float(item.get("equity", 0.0))
            unpnl = float(item.get("unrealizedPNL", 0.0))
            if asset and (abs(eq) > 1e-12 or abs(unpnl) > 1e-12):
                options_wallet[asset]["equity"] += eq
                options_wallet[asset]["unrealized_pnl"] += unpnl
        options_api_ok = True
    except Exception:
        pass

    return {
        "account_name": account_name,
        "snap": dict(snap),
        "open_dual": dict(open_dual),
        "api_dual_orders": api_dual_orders,
        "api_discount_orders": api_discount_orders,
        "dci_api_ok": dci_api_ok,
        "acc_api_ok": acc_api_ok,
        "dci_err_msg": dci_err_msg,
        "flex_count": flex_count,
        "locked_count": locked_count,
        "onchain_count": onchain_count,
        "margin_count": margin_count,
        "margin_debt": dict(margin_debt),
        "futures_wallet": dict(futures_wallet),
        "futures_api_ok": futures_api_ok,
        "options_wallet": dict(options_wallet),
        "options_api_ok": options_api_ok,
    }


def fetch_all_binance_accounts(accounts, known_coins=None, bot_extra_holdings=None):
    """
    彙總所有已設定的幣安帳戶（主帳戶 + 子帳戶）與交易機器人補充持倉。
    """
    if not accounts:
        print("[提示] 未設定有效的 BINANCE_API_KEY / BINANCE_API_SECRET，已改用純 CSV 計算。")
        return None, None, [], [], False, False, {}, False, {}, False, {}

    agg_snap = defaultdict(float)
    agg_open_dual = defaultdict(float)
    agg_dual_orders = []
    agg_discount_orders = []
    agg_futures_wallet = defaultdict(lambda: {"balance": 0.0, "unrealized_pnl": 0.0})
    agg_options_wallet = defaultdict(lambda: {"equity": 0.0, "unrealized_pnl": 0.0})
    agg_margin_debt = defaultdict(float)

    success_accounts = 0
    any_dci_ok = False
    any_acc_ok = False
    any_futures_ok = False
    any_options_ok = False
    total_flex = 0
    total_locked = 0
    total_onchain = 0
    total_margin = 0

    for acc in accounts:
        name = acc["name"]
        try:
            res = fetch_single_account_snapshot(name, acc["api_key"], acc["api_secret"], known_coins=known_coins)
            success_accounts += 1
            total_flex += res["flex_count"]
            total_locked += res["locked_count"]
            total_onchain += res.get("onchain_count", 0)
            total_margin += res.get("margin_count", 0)
            if res["dci_api_ok"]:
                any_dci_ok = True
            elif res["dci_err_msg"]:
                print(f"[API 雙幣查詢提示 - {name}] 無法讀取雙幣持倉（{res['dci_err_msg']}）")
            if res.get("acc_api_ok"):
                any_acc_ok = True
            if res["futures_api_ok"]:
                any_futures_ok = True
            if res["options_api_ok"]:
                any_options_ok = True

            for c, val in res["snap"].items():
                agg_snap[c] += val
            for c, val in res["open_dual"].items():
                agg_open_dual[c] += val
            agg_dual_orders.extend(res["api_dual_orders"])
            agg_discount_orders.extend(res.get("api_discount_orders", []))
            for c, fdata in res["futures_wallet"].items():
                agg_futures_wallet[c]["balance"] += fdata["balance"]
                agg_futures_wallet[c]["unrealized_pnl"] += fdata["unrealized_pnl"]
            for c, odata in res.get("options_wallet", {}).items():
                agg_options_wallet[c]["equity"] += odata["equity"]
                agg_options_wallet[c]["unrealized_pnl"] += odata["unrealized_pnl"]
            for c, dval in res.get("margin_debt", {}).items():
                agg_margin_debt[c] += dval
        except Exception as exc:
            print(f"[警告] 讀取「{name}」API 失敗（{exc}）")

    if success_accounts == 0:
        print("[提示] 所有幣安 API 帳戶讀取皆未成功，已自動改用純 CSV 計算。")
        return None, None, [], [], False, False, {}, False, {}, False, {}

    if bot_extra_holdings:
        for c, extra_amt in bot_extra_holdings.items():
            if extra_amt > 0:
                agg_snap[c] += extra_amt

    acc_label = f"{success_accounts} 個帳戶" if len(accounts) > 1 else "主帳戶"
    extra_parts = []
    if total_onchain > 0:
        extra_parts.append(f"鏈上收益 {total_onchain} 筆")
    if total_margin > 0:
        extra_parts.append(f"槓桿淨倉 {total_margin} 項")
    if bot_extra_holdings:
        extra_parts.append(f"策略補充 {len(bot_extra_holdings)} 幣")
    extra_suffix = ("、" + "、".join(extra_parts)) if extra_parts else ""

    print(
        f"[API 串接成功] 已讀取幣安即時餘額（{acc_label}、共 {len(agg_snap)} 個幣種｜"
        f"活期 {total_flex} 筆、定期 {total_locked} 筆、雙幣 {len(agg_dual_orders)} 筆、折扣購買 {len(agg_discount_orders)} 筆{extra_suffix}）"
    )
    return (
        dict(agg_snap),
        dict(agg_open_dual),
        agg_dual_orders,
        agg_discount_orders,
        any_dci_ok,
        any_acc_ok,
        dict(agg_futures_wallet),
        any_futures_ok,
        dict(agg_options_wallet),
        any_options_ok,
        dict(agg_margin_debt),
    )


def resolve_open_order_sub_dates(api_dual_orders, api_discount_orders, dedup_dual_orders, disc_csv_progress_items, tx_rows):
    used_dual_tx = set()
    for o in api_dual_orders:
        for rec in dedup_dual_orders.values():
            if (
                rec["product"] == o["product"]
                and rec["order_type"] == o["order_type"]
                and rec["settle_dt"] == o["settle_dt"]
                and rec["sub_coin"] == o["sub_coin"]
                and abs(rec["sub_amt"] - o["sub_amt"]) <= 1e-8
            ):
                if not o.get("sub_dt") and rec.get("sub_dt"):
                    o["sub_dt"] = rec["sub_dt"]
                if o.get("apr_pct") is None and rec.get("apr_pct") is not None:
                    o["apr_pct"] = rec["apr_pct"]
                if (not o.get("duration") or o["duration"] <= 0) and rec.get("duration", 0) > 0:
                    o["duration"] = rec["duration"]
                break

        if not o.get("sub_dt"):
            best_idx = None
            for idx, r in enumerate(tx_rows):
                if idx in used_dual_tx:
                    continue
                op_low = r["op"].lower()
                is_dual_sub = (
                    ("dual" in op_low or "双币" in op_low or "雙幣" in op_low)
                    and r["change"] < 0
                )
                if not is_dual_sub:
                    continue
                if r["coin"] == o["sub_coin"] and abs(abs(r["change"]) - o["sub_amt"]) <= 1e-8:
                    if not o["settle_dt"] or r["time"] <= o["settle_dt"]:
                        best_idx = idx
                        break
            if best_idx is not None:
                used_dual_tx.add(best_idx)
                o["sub_dt"] = tx_rows[best_idx]["time"]

        if (not o.get("duration") or o["duration"] <= 0) and o.get("sub_dt") and o.get("settle_dt"):
            o["duration"] = calc_duration_days(o["sub_dt"], o["settle_dt"])

        if not o.get("sub_dt"):
            dur = o.get("duration") or 0
            if o.get("settle_dt") and dur > 0:
                sdt = parse_dt_safe(o["settle_dt"])
                if sdt is not None:
                    est_sub = (sdt - timedelta(days=int(dur))).strftime("%Y-%m-%d")
                    o["sub_dt"] = f"{est_sub} (依天期推算)"

    used_disc_tx = set()
    for o in api_discount_orders:
        for rec in disc_csv_progress_items:
            if (
                rec.get("sub_dt")
                and rec["settle_dt"] == o["settle_dt"]
                and rec["sub_coin"] == o["sub_coin"]
                and abs(rec["sub_amt"] - o["sub_amt"]) <= 1e-8
            ):
                if not o.get("sub_dt"):
                    o["sub_dt"] = rec["sub_dt"]
                break

        if not o.get("sub_dt"):
            best_idx = None
            for idx, r in enumerate(tx_rows):
                if idx in used_disc_tx:
                    continue
                op_low = r["op"].lower()
                is_disc_sub = (
                    ("discount" in op_low or "accumulator" in op_low or "折价" in op_low or "折價" in op_low or "折扣" in op_low)
                    and r["change"] < 0
                )
                if not is_disc_sub:
                    continue
                if r["coin"] == o["sub_coin"] and abs(abs(r["change"]) - o["sub_amt"]) <= 1e-8:
                    if not o["settle_dt"] or r["time"] <= o["settle_dt"]:
                        best_idx = idx
                        break
            if best_idx is not None:
                used_disc_tx.add(best_idx)
                o["sub_dt"] = tx_rows[best_idx]["time"]

        if (not o.get("duration") or o["duration"] <= 0) and o.get("sub_dt") and o.get("settle_dt"):
            o["duration"] = calc_duration_days(o["sub_dt"], o["settle_dt"])

        if not o.get("sub_dt"):
            dur = o.get("duration") or 0
            if o.get("settle_dt") and dur > 0:
                sdt = parse_dt_safe(o["settle_dt"])
                if sdt is not None:
                    est_sub = (sdt - timedelta(days=int(dur))).strftime("%Y-%m-%d")
                    o["sub_dt"] = f"{est_sub} (依天期推算)"


def load_tx_rows(files):
    file_records = []
    total_raw_rows = 0
    utc_converted_files = 0

    for f_idx, path in enumerate(files):
        if not path or not os.path.exists(path):
            continue
        grouped_by_sig = defaultdict(list)
        with open(path, mode="r", encoding="utf-8-sig") as f:
            reader = csv.DictReader(f)
            tz_offset = detect_header_tz_offset(reader.fieldnames)
            if tz_offset != 0:
                utc_converted_files += 1
            for r_idx, row in enumerate(reader):
                time_raw = get_col_value(
                    row,
                    ("UTC_Time", "时间", "时间(UTC+8)", "时间(UTC)", "時間", "時間(UTC+8)", "時間(UTC)", "Time"),
                    1
                )
                change_raw = get_col_value(
                    row,
                    ("Change", "变更", "变化", "變化", "变动", "變動", "数量", "數量"),
                    5
                )
                if not time_raw or not change_raw:
                    continue
                try:
                    chg_val = float(change_raw.replace(",", ""))
                except ValueError:
                    continue

                total_raw_rows += 1
                norm_time = normalize_dt(time_raw, offset_hours=tz_offset)
                user_id = get_col_value(row, ("User_ID", "User ID", "用户ID", "用戶ID", "UID"), 0)
                account = get_col_value(row, ("Account", "账户", "帳戶"), 2)
                acc_cat = normalize_account_category(account)
                op = get_col_value(row, ("Operation", "操作", "类别", "類別"), 3)
                coin = get_col_value(row, ("Coin", "币种", "幣種", "资产", "資產"), 4).upper()
                remark = get_col_value(row, ("Remark", "备注", "備註"), 6)

                sig = (user_id, norm_time, acc_cat, coin, round(chg_val, 10))
                grouped_by_sig[sig].append({
                    "order": (norm_time, f_idx, r_idx),
                    "time": norm_time,
                    "account": account,
                    "acc_cat": acc_cat,
                    "op": op,
                    "coin": coin,
                    "change": chg_val,
                    "remark": remark,
                })
        file_records.append(grouped_by_sig)

    all_sigs = set()
    for g in file_records:
        all_sigs.update(g.keys())

    rows = []
    for sig in all_sigs:
        best_list = max((g[sig] for g in file_records if sig in g), key=len)
        for dup_i, base in enumerate(best_list):
            item = dict(base)
            item["order"] = (base["order"][0], base["order"][1], base["order"][2], dup_i)
            rows.append(item)

    rows.sort(key=lambda x: x["order"])
    return rows, total_raw_rows, utc_converted_files


def pair_binance_convert_rows(convert_rows, max_gap_seconds=3):
    enriched = []
    for idx, r in enumerate(convert_rows):
        enriched.append((parse_dt_safe(r["time"]), idx, r))
    enriched.sort(key=lambda x: (x[0] or datetime.min, x[1]))

    used = set()
    paired_groups = []
    for i, (dt1, idx1, r1) in enumerate(enriched):
        if i in used:
            continue
        best_j = None
        best_diff = float(max_gap_seconds) + 1.0
        if dt1 is not None:
            for j in range(i + 1, len(enriched)):
                if j in used:
                    continue
                dt2, _, r2 = enriched[j]
                if dt2 is None:
                    continue
                diff = (dt2 - dt1).total_seconds()
                if diff > max_gap_seconds:
                    break
                if r1["acc_cat"] == r2["acc_cat"] and r1["remark"] == r2["remark"]:
                    if (r1["change"] > 0 and r2["change"] < 0) or (r1["change"] < 0 and r2["change"] > 0):
                        if diff < best_diff:
                            best_diff = diff
                            best_j = j
        used.add(i)
        if best_j is not None:
            used.add(best_j)
            _, _, r2 = enriched[best_j]
            paired_groups.append((r1["time"], r1["acc_cat"], "Binance Convert", r1["remark"], [r1, r2]))
        else:
            paired_groups.append((r1["time"], r1["acc_cat"], "Binance Convert", r1["remark"], [r1]))
    return paired_groups


def build_earn_progress_line(
    label,
    completed_dates,
    csv_orders,
    api_orders,
    api_ok,
    now_local_str,
):
    today_str = now_local_str[:10]
    active_sigs = set()
    active_sub_dates = []
    active_settle_dates = []
    stale_unsettled_sub_dates = []

    if api_ok:
        for o in api_orders:
            sub_dt = o.get("sub_dt") or ""
            settle_dt = o.get("settle_dt") or ""
            sig = (sub_dt[:10], settle_dt[:16], round(float(o.get("sub_amt") or 0.0), 6), str(o.get("sub_coin") or "").upper())
            if sig in active_sigs:
                continue
            active_sigs.add(sig)
            if sub_dt:
                active_sub_dates.append(sub_dt[:10])
            if settle_dt:
                active_settle_dates.append(settle_dt[:10])

    for rec in csv_orders:
        sub_dt = rec.get("sub_dt") or ""
        settle_dt = rec.get("settle_dt") or ""
        if rec.get("is_settled", False):
            continue
        if settle_dt and settle_dt > now_local_str:
            if not api_ok:
                sig = (sub_dt[:10], settle_dt[:16], round(float(rec.get("sub_amt") or 0.0), 6), str(rec.get("sub_coin") or "").upper())
                if sig not in active_sigs:
                    active_sigs.add(sig)
                    if sub_dt:
                        active_sub_dates.append(sub_dt[:10])
                    active_settle_dates.append(settle_dt[:10])
        else:
            if sub_dt:
                stale_unsettled_sub_dates.append(sub_dt[:10])

    if not completed_dates and not active_sigs and not stale_unsettled_sub_dates:
        return None

    notes = []
    if stale_unsettled_sub_dates:
        notes.append(f"有 {len(stale_unsettled_sub_dates)} 筆已到期單待補結算，最早申購：{min(stale_unsettled_sub_dates)}")
    if active_sigs:
        part = f"進行中 {len(active_sigs)} 筆"
        if active_sub_dates:
            part += f"，最早申購：{min(active_sub_dates)}"
        if active_settle_dates:
            part += f"、最近到期：{min(active_settle_dates)}"
        notes.append(part)

    note_str = ("｜" + "；".join(notes)) if notes else ""

    if completed_dates:
        min_ed = min(completed_dates)[:10]
        max_ed = min(max(completed_dates)[:10], today_str)
        try:
            base_next_start = (datetime.strptime(max_ed, "%Y-%m-%d") - timedelta(days=2)).strftime("%Y-%m-%d")
        except Exception:
            base_next_start = max_ed

        candidates = [base_next_start, today_str]
        if active_sub_dates:
            candidates.append(min(active_sub_dates))
        if stale_unsettled_sub_dates:
            candidates.append(min(stale_unsettled_sub_dates))
        next_ed_start = min(candidates)
        return f"[資料涵蓋進度] {label}：{min_ed} ~ {max_ed}（下次補檔建議起始日：{next_ed_start}{note_str}）"
    else:
        all_sub = active_sub_dates + stale_unsettled_sub_dates
        earliest_sub = min(all_sub) if all_sub else today_str
        return f"[資料涵蓋進度] {label}：尚無歷史 CSV（建議補檔起始日：{earliest_sub}{note_str}）"


def export_csv_reports(
    export_dir,
    summary_rows,
    detail_rows,
    futures_rows=None,
    options_rows=None,
    open_earn_rows=None,
):
    """
    將全幣種損益統計摘要、逐筆交易明細、合約、期權與進行中進階理財明細匯出至 export 資料夾。
    """
    os.makedirs(export_dir, exist_ok=True)
    summary_path = os.path.join(export_dir, "全幣種損益統計摘要.csv")
    detail_path = os.path.join(export_dir, "全幣種逐筆交易明細.csv")
    futures_path = os.path.join(export_dir, "合約帳戶損益統計.csv")
    options_path = os.path.join(export_dir, "期權帳戶損益統計.csv")
    open_earn_path = os.path.join(export_dir, "進行中進階理財明細.csv")

    summary_fields = [
        "Coin",
        "Total_Qty",
        "Liquid_Qty",
        "Locked_Dual_Qty",
        "Rewards_Qty",
        "Cost_Basis_USD",
        "Pure_Buy_Avg_USD",
        "Net_Breakeven_Avg_USD",
        "Current_Price_USD",
        "Price_Source",
        "Realized_PnL_USD",
        "Unrealized_PnL_USD",
    ]
    with open(summary_path, mode="w", newline="", encoding="utf-8-sig") as f:
        writer = csv.DictWriter(f, fieldnames=summary_fields)
        writer.writeheader()
        writer.writerows(summary_rows)

    detail_fields = [
        "Time",
        "Type",
        "Action",
        "Coin",
        "Quantity",
        "Unit_Price_USD",
        "Total_USD",
        "Realized_PnL_USD",
        "Remark",
    ]
    with open(detail_path, mode="w", newline="", encoding="utf-8-sig") as f:
        writer = csv.DictWriter(f, fieldnames=detail_fields)
        writer.writeheader()
        writer.writerows(detail_rows)

    exported = [summary_path, detail_path]
    if futures_rows:
        futures_fields = [
            "Coin",
            "CSV_Realized_And_Funding_PnL",
            "API_Wallet_Balance",
            "API_Unrealized_PnL",
            "Current_Price_USD",
            "Estimated_Total_Value_USD",
        ]
        with open(futures_path, mode="w", newline="", encoding="utf-8-sig") as f:
            writer = csv.DictWriter(f, fieldnames=futures_fields)
            writer.writeheader()
            writer.writerows(futures_rows)
        exported.append(futures_path)

    if options_rows:
        options_fields = [
            "Coin",
            "CSV_Options_PnL",
            "API_Options_Equity",
            "API_Unrealized_PnL",
            "Current_Price_USD",
            "Estimated_Total_Value_USD",
        ]
        with open(options_path, mode="w", newline="", encoding="utf-8-sig") as f:
            writer = csv.DictWriter(f, fieldnames=options_fields)
            writer.writeheader()
            writer.writerows(options_rows)
        exported.append(options_path)

    if open_earn_rows:
        open_earn_fields = [
            "Account",
            "Category",
            "Product",
            "Order_Type",
            "Subscribe_Time",
            "Settle_Time",
            "Duration_Days",
            "APR_Pct",
            "Invest_Amount",
            "Invest_Coin",
            "Target_Price",
            "KnockOut_Price",
            "Est_Exercised_Payout",
            "Est_Unexercised_Payout",
        ]
        with open(open_earn_path, mode="w", newline="", encoding="utf-8-sig") as f:
            writer = csv.DictWriter(f, fieldnames=open_earn_fields)
            writer.writeheader()
            writer.writerows(open_earn_rows)
        exported.append(open_earn_path)

    return exported


def print_onboarding_guide():
    print("\n" + "=" * 60)
    print("  歡迎使用幣安損益與持倉成本分析工具（首次執行引導）")
    print("=" * 60)
    print(f"目前 ./{IMPORT_FOLDER} 資料夾內尚無任何報表，且尚未啟用幣安 API。")
    print("請依照以下 3 步驟完成設定：")
    print(f"  1. 複製 {SECRETS_EXAMPLE_FILE} 並改名為 {SECRETS_FILE}，填入唯讀 API Key 並將 USE_BINANCE_API 設為 true。")
    print(f"  2. 至幣安網頁「資料下載中心」選擇【資產歷史 - 資金流水】（簡中為【资产历史 - 资金流水】）並選 CSV 格式，下載 .zip 壓縮檔直接放入 ./{IMPORT_FOLDER}。")
    print("  3. 再次執行 python main.py 即可自動計算所有持倉均價與損益（詳細步驟請參閱 README.md）。")
    print("=" * 60)


def main():
    secrets_cfg = load_secrets(SECRETS_FILE)
    resolved_accounts = secrets_cfg.get("RESOLVED_ACCOUNTS", [])
    only_active_coins = secrets_cfg.get("ONLY_ACTIVE_COINS", ONLY_ACTIVE_COINS)
    fiat_overrides = secrets_cfg.get("FIAT_BUY_COST_OVERRIDES", FIAT_BUY_COST_OVERRIDES)
    fallback_prices = secrets_cfg.get("FALLBACK_PRICES", FALLBACK_PRICES)
    bot_extra_holdings = secrets_cfg.get("BOT_OR_EXTRA_HOLDINGS", BOT_OR_EXTRA_HOLDINGS)

    tx_files, dual_files, discount_files, onchain_files = auto_discover_files(IMPORT_FOLDER)
    extra_scan_note = f" | 鏈上收益 {len(onchain_files)} 檔" if onchain_files else ""
    print(f"[自動掃描 ./{IMPORT_FOLDER}] 交易流水 {len(tx_files)} 檔 | 雙幣投資 {len(dual_files)} 檔 | 折扣購買 {len(discount_files)} 檔{extra_scan_note}")

    prices, price_sources = fetch_prices(fallback_prices=fallback_prices)
    tx_rows, raw_tx_count, utc_tx_files = load_tx_rows(tx_files)
    if raw_tx_count > 0:
        dup_tx_removed = raw_tx_count - len(tx_rows)
        tz_note = f"｜已將 {utc_tx_files} 份 UTC 檔自動轉為 UTC+8" if utc_tx_files > 0 else ""
        print(f"[交易流水跨語系去重] 原始讀取 {raw_tx_count} 筆 -> 去重後 {len(tx_rows)} 筆（剔除 {dup_tx_removed} 筆重複{tz_note}）")

    all_coins = set()
    for r in tx_rows:
        if r["coin"]:
            all_coins.add(r["coin"])

    wallet_snapshot = MANUAL_WALLET_SNAPSHOT
    open_dual_holdings = dict(MANUAL_OPEN_DUAL_HOLDINGS)
    api_dual_orders = []
    api_discount_orders = []
    futures_wallet_api = {}
    options_wallet_api = {}
    margin_debt_api = {}
    api_connected = False
    dci_api_ok = False
    acc_api_ok = False
    futures_api_ok = False
    options_api_ok = False

    if secrets_cfg["USE_BINANCE_API"]:
        known_coins = all_coins | set(prices.keys())
        (
            api_snap,
            api_dual,
            api_dual_orders,
            api_discount_orders,
            dci_api_ok,
            acc_api_ok,
            futures_wallet_api,
            futures_api_ok,
            options_wallet_api,
            options_api_ok,
            margin_debt_api,
        ) = fetch_all_binance_accounts(
            resolved_accounts,
            known_coins=known_coins,
            bot_extra_holdings=bot_extra_holdings,
        )
        if api_snap is not None:
            api_connected = True
            wallet_snapshot = api_snap
            open_dual_holdings = dict(api_dual or {})

    if not tx_files and not dual_files and not discount_files and not onchain_files and not api_connected:
        print_onboarding_guide()
        return

    liquid_qty = defaultdict(float)
    purchased_qty = defaultdict(float)
    cost_basis_usd = defaultdict(float)
    locked_qty = defaultdict(float)
    locked_purchased_qty = defaultdict(float)
    locked_cost_usd = defaultdict(float)
    realized_pnl_usd = defaultdict(float)
    rewards_qty = defaultdict(float)
    futures_pnl = defaultdict(float)
    futures_breakdown = defaultdict(lambda: defaultdict(float))
    options_pnl = defaultdict(float)
    trade_history = []
    missing_cost_records = []

    def total_qty(coin):
        return liquid_qty[coin] + locked_qty[coin]

    def total_purch_qty(coin):
        return purchased_qty[coin] + locked_purchased_qty[coin]

    def total_cost(coin):
        return cost_basis_usd[coin] + locked_cost_usd[coin]

    def pure_buy_avg(coin):
        if coin in STABLECOINS:
            return 1.0
        c, p = total_cost(coin), total_purch_qty(coin)
        return (c / p) if (c >= 0.01 and p > 1e-12) else 0.0

    def net_breakeven_avg(coin):
        if coin in STABLECOINS:
            return 1.0
        c, q = total_cost(coin), total_qty(coin)
        return (c / q) if (c >= 0.01 and q > 1e-12) else 0.0

    def consume_liquid(coin, qty):
        if qty <= 0 or coin in STABLECOINS:
            return 0.0, 0.0, 0.0
        avail = liquid_qty[coin]
        take = min(qty, max(0.0, avail))
        if take <= 1e-12:
            return 0.0, 0.0, 0.0
        ratio = take / avail
        taken_p = purchased_qty[coin] * ratio
        taken_c = cost_basis_usd[coin] * ratio
        liquid_qty[coin] = max(0.0, avail - take)
        purchased_qty[coin] = max(0.0, purchased_qty[coin] - taken_p)
        cost_basis_usd[coin] = max(0.0, cost_basis_usd[coin] - taken_c)
        return take, taken_p, taken_c

    def fee_map_to_usd(fees):
        tot_fee_usd = 0.0
        for fc, fq in fees.items():
            if fc in STABLECOINS:
                tot_fee_usd += fq
            elif fc in FIAT_CURRENCIES:
                tot_fee_usd += fq * prices.get(fc, 0.0)
            else:
                _, _, f_cost = consume_liquid(fc, fq)
                tot_fee_usd += f_cost
        return tot_fee_usd

    def add_buy(time_str, src_type, coin, prin_qty, int_qty, usd_cost, remark=""):
        if not coin or coin in FIAT_CURRENCIES:
            return
        all_coins.add(coin)
        total_in = prin_qty + int_qty
        if total_in <= 0:
            return
        if coin in STABLECOINS:
            liquid_qty[coin] += total_in
            purchased_qty[coin] += total_in
            cost_basis_usd[coin] += total_in
            return
        liquid_qty[coin] += total_in
        purchased_qty[coin] += prin_qty
        cost_basis_usd[coin] += usd_cost
        rewards_qty[coin] += int_qty
        trade_history.append({
            "Time": time_str,
            "Type": src_type,
            "Action": "BUY / ACQUIRE",
            "Coin": coin,
            "Quantity": total_in,
            "Unit_Price_USD": (usd_cost / prin_qty) if prin_qty > 1e-12 else 0.0,
            "Total_USD": usd_cost,
            "Realized_PnL_USD": 0.0,
            "Remark": remark,
        })

    def add_sell(time_str, src_type, coin, qty, usd_proceeds, remark=""):
        if not coin or qty <= 0 or coin in FIAT_CURRENCIES:
            return
        all_coins.add(coin)
        if coin in STABLECOINS:
            return
        taken_q, _, removed_cost = consume_liquid(coin, qty)
        pnl = usd_proceeds - removed_cost
        realized_pnl_usd[coin] += pnl
        trade_history.append({
            "Time": time_str,
            "Type": src_type,
            "Action": "SELL / DISPOSE",
            "Coin": coin,
            "Quantity": taken_q if taken_q > 0 else qty,
            "Unit_Price_USD": (usd_proceeds / qty) if qty > 0 else 0.0,
            "Total_USD": usd_proceeds,
            "Realized_PnL_USD": pnl,
            "Remark": remark,
        })

    events = []
    csv_open_dual_orders = []
    csv_subscribed_dual = defaultdict(float)
    now_local_str = datetime.now().strftime("%Y-%m-%d %H:%M:%S")

    # 雙幣投資 ＆ 雙幣投資 RFQ 歷史 CSV 解析（支援簡中／繁中／英文表頭、時區自動對齊與跨語系去重）
    dedup_dual_orders = {}
    raw_dual_parsed = 0
    for path in dual_files:
        if not path or not os.path.exists(path):
            continue
        meaningful_row_cnt = 0
        parsed_row_cnt = 0
        with open(path, mode="r", encoding="utf-8-sig") as f:
            reader = csv.DictReader(f)
            headers = reader.fieldnames or []
            tz_offset = detect_header_tz_offset(headers)
            for r in reader:
                if is_meaningful_csv_row(r):
                    meaningful_row_cnt += 1
                status = normalize_dual_status(get_col_value(r, ("状态", "狀態", "Status")))
                order_type = normalize_dual_order_type(get_col_value(r, ("订单类型", "訂單類型", "Order Type", "Type", "Side")))
                product = normalize_pair(get_col_value(r, ("产品", "產品", "Product", "Pair")))
                sub_dt = normalize_dt(get_col_value(r, ("订阅日期", "訂閱日期", "訂購日期", "申購日期", "Subscription Date", "Subscribe Date")), offset_hours=tz_offset)
                settle_dt = normalize_dt(get_col_value(r, ("结算日期", "結算日期", "Settlement Date", "Settle Date")), offset_hours=tz_offset)
                target_p = parse_number(get_col_value(r, ("目标价格", "目標價格", "Target Price", "Strike Price"))) or 0.0
                settle_p = parse_number(get_col_value(r, ("结算价格", "結算價格", "Settlement Price", "Settle Price"))) or 0.0
                sub_amt, sub_coin = parse_amt_coin(get_col_value(r, ("认购金额", "認購金額", "訂閱金額", "申購金額", "Subscription Amount", "Invest Amount")))
                settle_amt, settle_coin = parse_amt_coin(get_col_value(r, ("结算金额", "結算金額", "Settlement Amount", "Settle Amount")))
                apr_pct = parse_apr_pct(
                    get_col_value(r, ("APR", "年化收益率", "预计年化收益率", "預計年化收益率", "参考年化", "參考年化", "Annual Percentage Rate")),
                    from_api=False,
                )
                dur_days = int(parse_number(get_col_value(r, ("期限", "天期", "天数", "天數", "Duration", "Tenor"))) or 0)
                if dur_days <= 0:
                    dur_days = calc_duration_days(sub_dt, settle_dt)

                if not status or not sub_coin or sub_amt <= 0:
                    continue
                parsed_row_cnt += 1
                raw_dual_parsed += 1

                exe_coin = ""
                if "/" in product:
                    p_parts = product.split("/")
                    if len(p_parts) == 2:
                        exe_coin = p_parts[0] if order_type == "Buy Low" else p_parts[1]

                order_key = (product, order_type, sub_dt, settle_dt, sub_coin, round(sub_amt, 8), round(target_p, 8))
                record = {
                    "status": status,
                    "order_type": order_type,
                    "product": product,
                    "sub_dt": sub_dt,
                    "settle_dt": settle_dt,
                    "duration": dur_days,
                    "apr_pct": apr_pct,
                    "target_p": target_p,
                    "settle_p": settle_p,
                    "sub_amt": sub_amt,
                    "sub_coin": sub_coin,
                    "exe_coin": exe_coin,
                    "settle_amt": settle_amt,
                    "settle_coin": settle_coin,
                }
                existing = dedup_dual_orders.get(order_key)
                if existing is None or (existing["status"] != "Settled" and status == "Settled"):
                    dedup_dual_orders[order_key] = record
        if parsed_row_cnt == 0:
            if meaningful_row_cnt == 0:
                print(f"[提示] 雙幣投資檔案 {os.path.basename(path)} 內無任何紀錄（所選日期區間無資料）。")
            else:
                print(f"[警告] 雙幣投資檔案 {os.path.basename(path)} 未能解析任何紀錄，偵測到的表頭為：{headers}")

    if raw_dual_parsed > len(dedup_dual_orders):
        print(f"[雙幣投資跨語系去重] 原始讀取 {raw_dual_parsed} 筆 -> 去重後 {len(dedup_dual_orders)} 筆（剔除 {raw_dual_parsed - len(dedup_dual_orders)} 筆重複）")

    dual_completed_dates = []
    dual_csv_progress_items = []
    for rec in dedup_dual_orders.values():
        status = rec["status"]
        order_type = rec["order_type"]
        product = rec["product"]
        sub_dt = rec["sub_dt"]
        settle_dt = rec["settle_dt"]
        target_p = rec["target_p"]
        settle_p = rec["settle_p"]
        sub_amt = rec["sub_amt"]
        sub_coin = rec["sub_coin"]
        settle_amt = rec["settle_amt"]
        settle_coin = rec["settle_coin"]

        if sub_coin:
            all_coins.add(sub_coin)
        if settle_coin:
            all_coins.add(settle_coin)

        if sub_dt and sub_dt <= now_local_str:
            dual_completed_dates.append(sub_dt)
        if status == "Settled" and settle_dt and settle_dt <= now_local_str:
            dual_completed_dates.append(settle_dt)

        dual_csv_progress_items.append({
            "sub_dt": sub_dt,
            "settle_dt": settle_dt,
            "sub_amt": sub_amt,
            "sub_coin": sub_coin,
            "is_settled": (status == "Settled"),
        })

        if status == "Subscribed":
            if settle_dt and settle_dt <= now_local_str:
                continue
            csv_open_dual_orders.append({
                "account": "CSV",
                "product": product,
                "order_type": order_type,
                "sub_dt": sub_dt,
                "settle_dt": settle_dt,
                "duration": rec["duration"],
                "apr_pct": rec["apr_pct"],
                "sub_amt": sub_amt,
                "sub_coin": sub_coin,
                "exe_coin": rec["exe_coin"],
                "target_p": target_p,
            })
            if sub_coin and sub_amt > 0:
                csv_subscribed_dual[sub_coin] += sub_amt
            continue

        if status != "Settled" or not settle_coin:
            continue

        if settle_coin == sub_coin:
            # 未達標成交：退回原申購幣種（本金 + 利息）
            if settle_coin not in STABLECOINS:
                prin_qty = min(sub_amt, settle_amt)
                int_qty = max(0.0, settle_amt - prin_qty)
                if int_qty > 1e-12:
                    events.append({
                        "time": settle_dt,
                        "kind": "BUY",
                        "src": f"Dual_Unexercised_Yield_{product}",
                        "coin": settle_coin,
                        "prin_qty": 0.0,
                        "int_qty": int_qty,
                        "usd_cost": 0.0,
                        "remark": f"Sub {sub_dt} | Unexercised yield (target {target_p})",
                    })
        else:
            # 達標成交：已轉換為另一幣種
            if order_type == "Buy Low" and sub_coin in STABLECOINS and settle_coin not in STABLECOINS:
                prin_qty = (sub_amt / target_p) if target_p > 0 else settle_amt
                prin_qty = min(prin_qty, settle_amt)
                int_qty = max(0.0, settle_amt - prin_qty)
                events.append({
                    "time": settle_dt,
                    "kind": "BUY",
                    "src": f"Dual_BuyLow_{product}",
                    "coin": settle_coin,
                    "prin_qty": prin_qty,
                    "int_qty": int_qty,
                    "usd_cost": sub_amt,
                    "remark": f"Sub {sub_dt} | {sub_amt} {sub_coin} @ target {target_p} (settle {settle_p})",
                })
            elif order_type == "Sell High" and sub_coin not in STABLECOINS and settle_coin in STABLECOINS:
                events.append({
                    "time": settle_dt,
                    "kind": "SELL",
                    "src": f"Dual_SellHigh_Exercised_{product}",
                    "coin": sub_coin,
                    "sell_qty": sub_amt,
                    "usd_proceeds": settle_amt,
                    "remark": f"Sub {sub_dt} | {sub_amt} {sub_coin} @ target {target_p} -> {settle_amt:.4f} {settle_coin}",
                })
            else:
                # 幣本位雙幣交易對成交（如 ETH/BTC）：走 SWAP 繼承原始買入成本
                events.append({
                    "time": settle_dt,
                    "kind": "SWAP",
                    "src": f"Dual_CryptoSwap_{product}",
                    "outflows": {sub_coin: sub_amt},
                    "inflows": {settle_coin: settle_amt},
                    "fees": {},
                    "remark": f"Sub {sub_dt} | {sub_amt} {sub_coin} @ target {target_p} -> {settle_amt} {settle_coin}",
                })

    # 折扣購買（Discount Buy / 折扣买币 / 折價買幣）歷史 CSV 解析
    seen_disc = set()
    raw_disc_settled = 0
    disc_completed_dates = []
    disc_csv_progress_items = []
    for path in discount_files:
        if not path or not os.path.exists(path):
            continue
        meaningful_row_cnt = 0
        parsed_row_cnt = 0
        with open(path, mode="r", encoding="utf-8-sig") as f:
            reader = csv.DictReader(f)
            headers = reader.fieldnames or []
            tz_offset = detect_header_tz_offset(headers)
            for r in reader:
                if is_meaningful_csv_row(r):
                    meaningful_row_cnt += 1
                settle_dt = normalize_dt(get_col_value(r, ("结算日期", "結算日期", "Settlement Date", "Settle Date")), offset_hours=tz_offset)
                sub_dt = normalize_dt(get_col_value(r, ("订阅日期", "訂閱日期", "訂購日期", "申購日期", "Subscription Date", "Subscribe Date")), offset_hours=tz_offset)
                pair = normalize_pair(get_col_value(r, ("交易对", "交易對", "Pair", "Trading Pair", "Symbol")))
                sub_amt, sub_coin = parse_amt_coin(get_col_value(r, ("认购金额", "認購金額", "訂閱金額", "申購金額", "Subscription Amount", "Invest Amount")))
                target_p, _ = parse_amt_coin(get_col_value(r, ("目标买入价格", "目標買入價格", "Target Buy Price", "Strike Price")))
                settle_raw = get_col_value(r, ("结算金额", "結算金額", "Settlement Amount", "Settle Amount"))

                is_disc_unsettled = (not settle_raw or settle_raw.lower() == "nan" or settle_raw in ("-", "--"))
                if sub_coin and sub_amt > 0:
                    parsed_row_cnt += 1
                    if sub_dt and sub_dt <= now_local_str:
                        disc_completed_dates.append(sub_dt)
                    if not is_disc_unsettled and settle_dt and settle_dt <= now_local_str:
                        disc_completed_dates.append(settle_dt)
                    disc_csv_progress_items.append({
                        "sub_dt": sub_dt,
                        "settle_dt": settle_dt,
                        "sub_amt": sub_amt,
                        "sub_coin": sub_coin,
                        "is_settled": (not is_disc_unsettled),
                    })

                if is_disc_unsettled:
                    continue

                raw_disc_settled += 1
                asset_qty = 0.0
                stable_back = 0.0
                settle_sig_parts = []
                for part in settle_raw.split("/"):
                    val, c = parse_amt_coin(part)
                    if not c:
                        continue
                    settle_sig_parts.append((c, round(val, 8)))
                    if c in STABLECOINS:
                        stable_back += val
                    else:
                        asset_qty += val

                settle_sig_parts.sort()
                dedup_key = (pair, sub_dt, settle_dt, sub_coin, round(sub_amt, 8), round(target_p, 8), tuple(settle_sig_parts))
                if dedup_key in seen_disc:
                    continue
                seen_disc.add(dedup_key)

                settled_non_stable = [c_part for c_part, _ in settle_sig_parts if c_part not in STABLECOINS]
                if settled_non_stable:
                    target_coin = settled_non_stable[0]
                elif "/" in pair:
                    target_coin = pair.split("/")[0].upper()
                else:
                    target_coin = re.sub(r"(USDT|USDC|FDUSD|BUSD|TUSD|DAI|USDP|USD1)$", "", pair) or "ETH"

                if sub_coin:
                    all_coins.add(sub_coin)
                all_coins.add(target_coin)
                for c_part, _ in settle_sig_parts:
                    all_coins.add(c_part)

                if asset_qty > 0:
                    used_stable = max(0.0, sub_amt - stable_back) if stable_back > 0 else sub_amt
                    prin_qty = min(asset_qty, used_stable / target_p) if target_p > 0 else asset_qty
                    int_qty = max(0.0, asset_qty - prin_qty)
                    if int_qty <= 1e-7:
                        prin_qty = asset_qty
                        int_qty = 0.0
                    events.append({
                        "time": settle_dt,
                        "kind": "BUY",
                        "src": f"DiscountBuy_{pair}",
                        "coin": target_coin,
                        "prin_qty": prin_qty,
                        "int_qty": int_qty,
                        "usd_cost": used_stable,
                        "remark": f"Sub {sub_dt} | {used_stable:.4f} USD @ target {target_p}",
                    })
        if parsed_row_cnt == 0:
            if meaningful_row_cnt == 0:
                print(f"[提示] 折扣購買檔案 {os.path.basename(path)} 內無任何紀錄（所選日期區間無資料）。")
            else:
                print(f"[警告] 折扣購買檔案 {os.path.basename(path)} 未能解析任何紀錄，偵測到的表頭為：{headers}")

    if raw_disc_settled > len(seen_disc):
        print(f"[折扣購買跨語系去重] 原始已結算 {raw_disc_settled} 筆 -> 去重後 {len(seen_disc)} 筆（剔除 {raw_disc_settled - len(seen_disc)} 筆重複）")

    # 鏈上收益（On-Chain Yields / 链上赚币）獨立 CSV 解析（僅當未匯入交易流水時作為補充利息來源，避免與流水重複計息）
    if onchain_files and not tx_rows:
        seen_onchain = set()
        for path in onchain_files:
            if not path or not os.path.exists(path):
                continue
            with open(path, mode="r", encoding="utf-8-sig") as f:
                reader = csv.DictReader(f)
                tz_offset = detect_header_tz_offset(reader.fieldnames or [])
                for r in reader:
                    if not is_meaningful_csv_row(r):
                        continue
                    dt_val = normalize_dt(get_col_value(r, ("时间", "時間", "Time", "Date", "发放时间", "發放時間", "Distribution Date")), offset_hours=tz_offset)
                    rew_raw = get_col_value(r, ("奖励", "獎勵", "收益", "Reward", "Reward Amount", "Interest"))
                    r_amt, r_coin = parse_amt_coin(rew_raw)
                    if not r_coin:
                        r_coin = get_col_value(r, ("币种", "幣種", "Asset", "Coin")).upper()
                        r_amt = parse_number(rew_raw) or 0.0
                    if dt_val and r_coin and r_amt > 0:
                        okey = (dt_val, r_coin, round(r_amt, 10))
                        if okey not in seen_onchain:
                            seen_onchain.add(okey)
                            events.append({
                                "time": dt_val,
                                "kind": "BUY",
                                "src": "OnChain_Yields_CSV",
                                "coin": r_coin,
                                "prin_qty": 0.0,
                                "int_qty": r_amt,
                                "usd_cost": 0.0,
                                "remark": "On-Chain Yields Reward",
                            })

    # 自動補回 API 進行中理財訂單的申購日期
    if api_dual_orders or api_discount_orders:
        resolve_open_order_sub_dates(
            api_dual_orders,
            api_discount_orders,
            dedup_dual_orders,
            disc_csv_progress_items,
            tx_rows,
        )

    if dci_api_ok:
        open_dual_orders = api_dual_orders
    else:
        open_dual_orders = csv_open_dual_orders
        if csv_subscribed_dual:
            for c, d_amt in csv_subscribed_dual.items():
                open_dual_holdings[c] = open_dual_holdings.get(c, 0.0) + d_amt
                if api_connected and isinstance(wallet_snapshot, dict):
                    wallet_snapshot[c] = wallet_snapshot.get(c, 0.0) + d_amt

    # 印出資料涵蓋進度與下次補檔建議起始日
    today_str = now_local_str[:10]
    if tx_rows:
        min_tx_dt = tx_rows[0]["time"][:10]
        max_tx_dt = min(tx_rows[-1]["time"][:10], today_str)
        try:
            next_start = min(
                (datetime.strptime(max_tx_dt, "%Y-%m-%d") - timedelta(days=2)).strftime("%Y-%m-%d"),
                today_str,
            )
        except Exception:
            next_start = max_tx_dt
        print(f"[資料涵蓋進度] 交易流水：{min_tx_dt} ~ {max_tx_dt}（下次補檔建議起始日：{next_start}）")

    dual_progress = build_earn_progress_line(
        "雙幣投資",
        dual_completed_dates,
        dual_csv_progress_items,
        api_dual_orders,
        dci_api_ok,
        now_local_str,
    )
    if dual_progress:
        print(dual_progress)

    disc_progress = build_earn_progress_line(
        "折扣購買",
        disc_completed_dates,
        disc_csv_progress_items,
        api_discount_orders,
        acc_api_ok,
        now_local_str,
    )
    if disc_progress:
        print(disc_progress)

    # 交易流水解析引擎（過濾中英文雙幣投資、雙幣 RFQ 與折扣購買流水，避免與獨立理財報表重複計帳）
    non_struct_rows = [
        r for r in tx_rows
        if not re.search(r"dual|discount|accumulator|双币|雙幣|折价|折價|折扣", r["op"], flags=re.IGNORECASE)
    ]
    convert_ops = {"binance convert", "convert", "闪兑", "閃兌"}
    convert_rows = [r for r in non_struct_rows if r["op"].strip().lower() in convert_ops]
    regular_rows = [r for r in non_struct_rows if r["op"].strip().lower() not in convert_ops]

    grouped_tx = defaultdict(list)
    for r in regular_rows:
        acc_lower, op, coin, chg = r["account"].lower(), r["op"], r["coin"], r["change"]

        # 1. 合約帳戶（U本位 & 幣本位 Futures）
        if any(k in acc_lower for k in ("futures", "合约", "合約")) or any(k in op for k in FUTURES_KEYWORDS):
            if any(k in op for k in ("Transfer", "划转", "劃轉", "Margin Swap")):
                continue
            futures_pnl[coin] += chg
            op_low = op.lower()
            if "funding" in op_low or "资金" in op or "資金" in op:
                futures_breakdown[coin]["funding_fee"] += chg
            elif any(k in op for k in FEE_KEYWORDS):
                futures_breakdown[coin]["commission"] += chg
            else:
                futures_breakdown[coin]["realized_pnl"] += chg
            continue

        # 2. 歐式期權帳戶（Options）
        if any(k in acc_lower for k in ("options", "option", "期权", "期權")) or any(k.lower() in op.lower() for k in OPTIONS_KEYWORDS):
            if any(k in op for k in ("Transfer", "划转", "劃轉")):
                continue
            options_pnl[coin] += chg
            continue

        # 3. 質押借幣與槓桿借還本金排除
        if any(k.lower() in op.lower() for k in IGNORE_LOAN_KEYWORDS):
            continue

        # 4. 現貨、網格、馬丁格爾、定投、小額兌換 BNB、鏈上質押憑證（ETH <-> WBETH）合併
        if op in TRADE_LEG_OPS:
            grouped_tx[(r["time"], r["acc_cat"], "SPOT_OR_STRATEGY_TRADE", r["remark"])].append(r)
        elif any(k in op.lower() for k in ("auto-invest", "定投")):
            # 定投常由 Spot/Funding 扣款並直接申購至 Earn，跨帳戶合併以免漏算買入成本
            grouped_tx[(r["time"], "AUTO_INVEST", "AUTO_INVEST", r["remark"])].append(r)
        else:
            grouped_tx[(r["time"], r["acc_cat"], op, r["remark"])].append(r)

    # 閃兌（Binance Convert）允許 ±3 秒跨列配對
    for t_str, acc_cat, op, rem, grp in pair_binance_convert_rows(convert_rows):
        grouped_tx[(t_str, acc_cat, op, rem)].extend(grp)

    for (t_str, _, op, remark), grp in grouped_tx.items():
        net_chg = defaultdict(float)
        fee_by_coin = defaultdict(float)
        for r in grp:
            if any(k.lower() in r["op"].lower() for k in FEE_KEYWORDS):
                fee_by_coin[r["coin"]] += abs(r["change"])
            else:
                net_chg[r["coin"]] += r["change"]

        # 若手續費直接從買入幣種內扣（如網格買入 ETH 扣 ETH 手續費），直接折減實拿數量
        for fc, fqty in list(fee_by_coin.items()):
            if net_chg.get(fc, 0.0) > fqty:
                net_chg[fc] -= fqty
                fee_by_coin[fc] = 0.0

        outflows = {c: abs(v) for c, v in net_chg.items() if v < -1e-12}
        inflows = {c: v for c, v in net_chg.items() if v > 1e-12}
        rem_fees = {c: q for c, q in fee_by_coin.items() if q > 1e-12}

        # 判斷是否為「同幣種內部劃轉／賺幣申贖」（跳過），若是「不同幣種質押兌換（如 ETH -> WBETH）」則放行作為 SWAP 繼承成本
        is_skip_op = (
            any(k.lower() in op.lower() for k in SKIP_PRINCIPAL_KEYWORDS)
            and not any(k.lower() in op.lower() for k in REWARD_KEYWORDS)
        )
        if is_skip_op:
            distinct_out = set(outflows.keys())
            distinct_in = set(inflows.keys())
            if not (distinct_out and distinct_in and distinct_out != distinct_in):
                continue

        if outflows and inflows:
            stable_out = sum(q for c, q in outflows.items() if c in STABLECOINS)
            stable_in = sum(q for c, q in inflows.items() if c in STABLECOINS)
            if stable_out > 0 and stable_in == 0:
                events.append({
                    "time": t_str, "kind": "BUY_WITH_STABLE", "src": op,
                    "inflows": inflows, "stable_out": stable_out, "fees": rem_fees,
                    "remark": remark or f"Spent {stable_out:.4f} USD",
                })
            elif stable_in > 0 and stable_out == 0:
                events.append({
                    "time": t_str, "kind": "SELL_FOR_STABLE", "src": op,
                    "outflows": outflows, "stable_in": stable_in, "fees": rem_fees,
                    "remark": remark or f"Received {stable_in:.4f} USD",
                })
            else:
                events.append({
                    "time": t_str, "kind": "SWAP", "src": op,
                    "outflows": outflows, "inflows": inflows, "fees": rem_fees,
                    "remark": remark or "Crypto-to-Crypto Swap",
                })
        elif inflows and not outflows:
            is_reward = any(k.lower() in op.lower() for k in REWARD_KEYWORDS)
            is_c2c_fiat = any(k.lower() in op.lower() for k in C2C_FIAT_KEYWORDS)
            is_deposit = any(k in op for k in DEPOSIT_KEYWORDS)
            for in_c, in_q in inflows.items():
                if in_c in STABLECOINS or in_c in FIAT_CURRENCIES:
                    continue
                if is_reward:
                    events.append({
                        "time": t_str, "kind": "BUY", "src": op, "coin": in_c,
                        "prin_qty": 0.0, "int_qty": in_q, "usd_cost": 0.0,
                        "remark": remark or "Earn / On-Chain Interest & Reward"
                    })
                elif is_c2c_fiat or is_deposit:
                    has_override = t_str in fiat_overrides
                    override_usd = float(fiat_overrides.get(t_str, 0.0))
                    if not has_override:
                        missing_cost_records.append((t_str, in_c, in_q, op))
                    # 若使用者明確在 FIAT_BUY_COST_OVERRIDES 填入 0，代表確認為零成本空投/水龍頭轉入，歸入 int_qty 不稀釋純買入均價
                    if has_override and override_usd <= 0:
                        events.append({
                            "time": t_str, "kind": "BUY", "src": op, "coin": in_c,
                            "prin_qty": 0.0, "int_qty": in_q, "usd_cost": 0.0,
                            "remark": remark or "Confirmed Zero-Cost Transfer / Faucet"
                        })
                    else:
                        default_rem = "C2C / Fiat Buy" if is_c2c_fiat else "External Deposit"
                        events.append({
                            "time": t_str, "kind": "BUY", "src": op, "coin": in_c,
                            "prin_qty": in_q, "int_qty": 0.0, "usd_cost": override_usd,
                            "remark": remark or (f"{default_rem} (Manual USD Cost)" if override_usd > 0 else f"{default_rem} (Unrecorded Cost)")
                        })
        elif outflows and not inflows:
            is_withdraw = any(k.lower() in op.lower() for k in WITHDRAW_KEYWORDS)
            for out_c, out_q in outflows.items():
                if out_c in STABLECOINS or out_c in FIAT_CURRENCIES:
                    continue
                if is_withdraw:
                    p_usd = prices.get(out_c, 0.0)
                    events.append({
                        "time": t_str, "kind": "SELL", "src": op, "coin": out_c,
                        "sell_qty": out_q, "usd_proceeds": out_q * p_usd,
                        "remark": remark or "Withdraw / Pay / Spend"
                    })

    # 嚴格依時間順序重播（BUY -> SWAP -> SELL），確保幣幣交換與小額兌換 BNB 能繼承正確的歷史成本
    kind_order = {"BUY": 0, "BUY_WITH_STABLE": 0, "SWAP": 1, "SELL": 2, "SELL_FOR_STABLE": 2}
    events.sort(key=lambda x: (x["time"], kind_order.get(x["kind"], 9)))

    for ev in events:
        k = ev["kind"]
        if k == "BUY":
            add_buy(
                ev["time"], ev["src"], ev["coin"],
                ev["prin_qty"], ev["int_qty"], ev["usd_cost"], ev.get("remark", "")
            )
        elif k == "BUY_WITH_STABLE":
            tot_cost_tx = ev["stable_out"] + fee_map_to_usd(ev["fees"])
            inflows = ev["inflows"]
            est_vals = {c: q * prices.get(c, 1.0) for c, q in inflows.items()}
            sum_est = sum(est_vals.values())
            for in_c, in_q in inflows.items():
                w = (est_vals[in_c] / sum_est) if (sum_est > 0 and len(inflows) > 1) else (1.0 / len(inflows))
                add_buy(
                    ev["time"], ev["src"], in_c,
                    in_q, 0.0, tot_cost_tx * w, ev.get("remark", "")
                )
        elif k == "SELL":
            add_sell(
                ev["time"], ev["src"], ev["coin"],
                ev["sell_qty"], ev["usd_proceeds"], ev.get("remark", "")
            )
        elif k == "SELL_FOR_STABLE":
            net_proc = max(0.0, ev["stable_in"] - fee_map_to_usd(ev["fees"]))
            outflows = ev["outflows"]
            est_vals = {c: q * prices.get(c, 1.0) for c, q in outflows.items()}
            sum_est = sum(est_vals.values())
            for out_c, out_q in outflows.items():
                w = (est_vals[out_c] / sum_est) if (sum_est > 0 and len(outflows) > 1) else (1.0 / len(outflows))
                add_sell(
                    ev["time"], ev["src"], out_c,
                    out_q, net_proc * w, ev.get("remark", "")
                )
        elif k == "SWAP":
            total_transferred_usd = fee_map_to_usd(ev["fees"])
            for out_c, out_q in ev["outflows"].items():
                if out_c in STABLECOINS:
                    total_transferred_usd += out_q
                elif out_c in FIAT_CURRENCIES:
                    total_transferred_usd += out_q * prices.get(out_c, 0.0)
                else:
                    taken_q, _, val_usd = consume_liquid(out_c, out_q)
                    if taken_q <= 1e-12 and prices.get(out_c, 0.0) > 0:
                        val_usd = out_q * prices[out_c]
                    total_transferred_usd += val_usd
            inflows = ev["inflows"]
            est_vals = {c: q * prices.get(c, 1.0) for c, q in inflows.items()}
            sum_est = sum(est_vals.values())
            for in_c, in_qty in inflows.items():
                w = (est_vals[in_c] / sum_est) if (sum_est > 0 and len(inflows) > 1) else (1.0 / len(inflows))
                add_buy(
                    ev["time"], ev["src"], in_c,
                    in_qty, 0.0, total_transferred_usd * w, ev.get("remark", "")
                )

    if isinstance(wallet_snapshot, dict) and wallet_snapshot:
        target_coins = all_coins | set(wallet_snapshot.keys())
        for coin in target_coins:
            if coin in FIAT_CURRENCIES:
                continue
            all_coins.add(coin)
            snap_total = wallet_snapshot.get(coin, 0.0)
            if coin in STABLECOINS:
                liquid_qty[coin] = snap_total
                purchased_qty[coin] = snap_total
                cost_basis_usd[coin] = snap_total
                locked_qty[coin] = 0.0
                locked_purchased_qty[coin] = 0.0
                locked_cost_usd[coin] = 0.0
                continue

            open_dual = min(snap_total, open_dual_holdings.get(coin, 0.0))
            target_liq = max(0.0, snap_total - open_dual)

            curr_total = liquid_qty[coin] + locked_qty[coin]
            if curr_total > 1e-12:
                total_p = purchased_qty[coin] + locked_purchased_qty[coin]
                total_c = cost_basis_usd[coin] + locked_cost_usd[coin]
                if snap_total < curr_total:
                    adj_p = total_p * (snap_total / curr_total)
                    adj_c = total_c * (snap_total / curr_total)
                else:
                    adj_p = total_p
                    adj_c = total_c
                    rewards_qty[coin] += (snap_total - curr_total)
            else:
                adj_p = snap_total
                adj_c = 0.0

            liq_ratio = (target_liq / snap_total) if snap_total > 1e-12 else 0.0
            lock_ratio = 1.0 - liq_ratio

            liquid_qty[coin] = target_liq
            purchased_qty[coin] = adj_p * liq_ratio
            cost_basis_usd[coin] = adj_c * liq_ratio

            locked_qty[coin] = open_dual
            locked_purchased_qty[coin] = adj_p * lock_ratio
            locked_cost_usd[coin] = adj_c * lock_ratio
    elif open_dual_holdings:
        for coin, d_amt in open_dual_holdings.items():
            if coin in STABLECOINS or coin in FIAT_CURRENCIES:
                continue
            curr_liq = liquid_qty[coin]
            take_lock = min(curr_liq, d_amt)
            if take_lock > 1e-12 and curr_liq > 1e-12:
                ratio = take_lock / curr_liq
                mov_p = purchased_qty[coin] * ratio
                mov_c = cost_basis_usd[coin] * ratio
                liquid_qty[coin] = curr_liq - take_lock
                purchased_qty[coin] -= mov_p
                cost_basis_usd[coin] -= mov_c
                locked_qty[coin] += take_lock
                locked_purchased_qty[coin] += mov_p
                locked_cost_usd[coin] += mov_c

    summary_rows = []
    mode_label = "API 即時全帳戶校準" if api_connected else "純 CSV 歷史推算"
    print(f"\n=== 全幣種損益統計摘要（{mode_label}）===")

    total_non_stable_val_usd = 0.0
    total_non_stable_cost_usd = 0.0
    total_non_stable_realized_usd = 0.0
    total_non_stable_unrealized_usd = 0.0
    total_stable_usd = 0.0
    unpriced_held_coins = []

    for coin in sorted(all_coins):
        if coin in FIAT_CURRENCIES:
            continue
        mapped_coin, is_ld = resolve_ld_token(coin, all_coins)
        if coin in STABLECOINS or (is_ld and mapped_coin in STABLECOINS):
            total_stable_usd += total_qty(coin)
            continue
        q = total_qty(coin)
        r_qty = rewards_qty[coin]
        c_usd = total_cost(coin)
        r_pnl = realized_pnl_usd[coin]
        p_now = prices.get(coin, 0.0)
        p_src = price_sources.get(coin, "無報價")
        u_pnl = (q * p_now) - c_usd

        if q > 1e-12:
            if p_now <= 0:
                unpriced_held_coins.append(coin)
            total_non_stable_val_usd += q * p_now
            total_non_stable_cost_usd += c_usd
            total_non_stable_unrealized_usd += u_pnl
        total_non_stable_realized_usd += r_pnl

        p_buy_avg = pure_buy_avg(coin)
        n_be_avg = net_breakeven_avg(coin)

        summary_rows.append({
            "Coin": coin,
            "Total_Qty": round(q, 10),
            "Liquid_Qty": round(liquid_qty[coin], 10),
            "Locked_Dual_Qty": round(locked_qty[coin], 10),
            "Rewards_Qty": round(r_qty, 10),
            "Cost_Basis_USD": round(c_usd, 6),
            "Pure_Buy_Avg_USD": round(p_buy_avg, 8),
            "Net_Breakeven_Avg_USD": round(n_be_avg, 8),
            "Current_Price_USD": round(p_now, 8),
            "Price_Source": p_src,
            "Realized_PnL_USD": round(r_pnl, 6),
            "Unrealized_PnL_USD": round(u_pnl, 6),
        })

        if only_active_coins and (q <= 1e-12 and abs(r_pnl) <= 1e-6 and r_qty <= 1e-12):
            continue
        print(f"\n【{coin}】")
        print(f"  真實總持倉數量     : {q:.10f} {coin}（可用/活期/質押 {liquid_qty[coin]:.10f} + 進階理財鎖倉 {locked_qty[coin]:.6f}）")
        print(f"  累積賺取免費幣息   : +{r_qty:.10f} {coin}")
        print(f"  純買入平均價格     : {format_usd_price(p_buy_avg)} USD")
        print(f"  含息損益兩平價格   : {format_usd_price(n_be_avg)} USD")
        print(f"  目前市場即時現價   : {format_usd_price(p_now)} USD（來源：{p_src}）")
        print(f"  歷史賣出已實現盈虧 : {r_pnl:+,.2f} USD")
        print(f"  目前持倉未實現盈虧 : {u_pnl:+,.2f} USD")

    # 彙整並印出合約帳戶損益統計
    futures_coins = sorted(set(futures_pnl.keys()) | set(futures_wallet_api.keys()))
    futures_rows = []
    for f_coin in futures_coins:
        csv_fpnl = futures_pnl.get(f_coin, 0.0)
        api_fbal = futures_wallet_api.get(f_coin, {}).get("balance", 0.0)
        api_funpnl = futures_wallet_api.get(f_coin, {}).get("unrealized_pnl", 0.0)
        if abs(csv_fpnl) <= 1e-8 and abs(api_fbal) <= 1e-8 and abs(api_funpnl) <= 1e-8:
            continue
        p_now = prices.get(f_coin, 1.0 if f_coin in STABLECOINS else 0.0)
        est_usd = (api_fbal + api_funpnl) * p_now
        futures_rows.append({
            "Coin": f_coin,
            "CSV_Realized_And_Funding_PnL": round(csv_fpnl, 8),
            "API_Wallet_Balance": round(api_fbal, 8),
            "API_Unrealized_PnL": round(api_funpnl, 8),
            "Current_Price_USD": round(p_now, 8),
            "Estimated_Total_Value_USD": round(est_usd, 6),
        })

    if futures_rows:
        print("\n=== 合約帳戶損益統計（Futures）===")
        for fr in futures_rows:
            f_coin = fr["Coin"]
            bd = futures_breakdown[f_coin]
            print(f"\n【合約 - {f_coin}】")
            print(
                f"  歷史已實現總淨盈虧 : {fr['CSV_Realized_And_Funding_PnL']:+,.6f} {f_coin} "
                f"（交易盈虧 {bd['realized_pnl']:+,.6f}｜資金費率 {bd['funding_fee']:+,.6f}｜手續費 {bd['commission']:+,.6f}）"
            )
            if futures_api_ok:
                print(
                    f"  目前合約錢包餘額   : {fr['API_Wallet_Balance']:,.6f} {f_coin}"
                    f"（未實現盈虧 {fr['API_Unrealized_PnL']:+,.6f} {f_coin}｜估值約 ${fr['Estimated_Total_Value_USD']:,.2f} USD）"
                )

    # 彙整並印出歐式期權帳戶損益統計（若有紀錄或持倉）
    options_coins = sorted(set(options_pnl.keys()) | set(options_wallet_api.keys()))
    options_rows = []
    for o_coin in options_coins:
        csv_opnl = options_pnl.get(o_coin, 0.0)
        api_oeq = options_wallet_api.get(o_coin, {}).get("equity", 0.0)
        api_oun = options_wallet_api.get(o_coin, {}).get("unrealized_pnl", 0.0)
        if abs(csv_opnl) <= 1e-8 and abs(api_oeq) <= 1e-8 and abs(api_oun) <= 1e-8:
            continue
        p_now = prices.get(o_coin, 1.0 if o_coin in STABLECOINS else 0.0)
        est_usd = api_oeq * p_now
        options_rows.append({
            "Coin": o_coin,
            "CSV_Options_PnL": round(csv_opnl, 8),
            "API_Options_Equity": round(api_oeq, 8),
            "API_Unrealized_PnL": round(api_oun, 8),
            "Current_Price_USD": round(p_now, 8),
            "Estimated_Total_Value_USD": round(est_usd, 6),
        })

    if options_rows:
        print("\n=== 期權帳戶損益統計（Options）===")
        for orow in options_rows:
            o_coin = orow["Coin"]
            print(f"\n【期權 - {o_coin}】")
            print(f"  歷史期權權利金/結算淨盈虧 : {orow['CSV_Options_PnL']:+,.6f} {o_coin}")
            if options_api_ok:
                print(
                    f"  目前期權帳戶淨權益       : {orow['API_Options_Equity']:,.6f} {o_coin}"
                    f"（未實現盈虧 {orow['API_Unrealized_PnL']:+,.6f} {o_coin}｜估值約 ${orow['Estimated_Total_Value_USD']:,.2f} USD）"
                )

    # 若有進行中的槓桿借款，顯示負債提醒（淨資產已自動計入上方全幣種明細）
    if margin_debt_api:
        debt_items = [f"{amt:.6f} {c}" for c, amt in sorted(margin_debt_api.items()) if amt > 1e-8]
        if debt_items:
            print(f"\n[槓桿負債提醒] 目前槓桿帳戶未還借款與應計利息：{', '.join(debt_items)}（全幣種持倉已自動扣除借款，僅計入自有淨權益）")

    # 全帳戶現貨與理財資產總覽加總
    print("\n=== 全帳戶現貨與理財資產總覽（USD）===")
    print(f"  非穩定幣持倉總市值 : ${total_non_stable_val_usd:,.2f} USD")
    print(f"  非穩定幣投入總成本 : ${total_non_stable_cost_usd:,.2f} USD")
    print(f"  持倉未實現總盈虧   : {total_non_stable_unrealized_usd:+,.2f} USD")
    print(f"  歷史已實現總盈虧   : {total_non_stable_realized_usd:+,.2f} USD")
    if total_stable_usd > 0:
        print(f"  穩定幣總餘額（含鎖倉）: ${total_stable_usd:,.2f} USD")
    if unpriced_held_coins:
        print(f"  [報價提醒] 以下持倉幣種暫無即時報價，市值以 0 計算：{', '.join(unpriced_held_coins)}")

    if missing_cost_records:
        print(f"\n[待補成本提醒] 偵測到 {len(missing_cost_records)} 筆 C2C 買幣或外部轉入紀錄尚未填寫美金成本（目前以 $0 計算）：")
        for m_dt, m_coin, m_qty, m_op in missing_cost_records:
            print(f'  "{m_dt}": 0.0,  # {m_op} | +{m_qty:.8f} {m_coin}')
        print(f"  -> 若需計入成本（或填 0 確認為免費外部空投），可將上述時間複製貼入 {SECRETS_FILE} 的 FIAT_BUY_COST_OVERRIDES 欄位中。")

    open_dual_orders.sort(key=lambda x: (x["settle_dt"], x["sub_dt"]))
    api_discount_orders.sort(key=lambda x: (x["settle_dt"], x["sub_dt"]))

    open_earn_rows = []
    for o in open_dual_orders:
        exe_payout_str, unexe_payout_str = calc_dual_estimated_payouts(o)
        open_earn_rows.append({
            "Account": o.get("account", "主帳戶"),
            "Category": "Dual Investment",
            "Product": o.get("product", ""),
            "Order_Type": o.get("order_type", ""),
            "Subscribe_Time": o.get("sub_dt", ""),
            "Settle_Time": o.get("settle_dt", ""),
            "Duration_Days": o.get("duration") or "",
            "APR_Pct": round(o["apr_pct"], 4) if o.get("apr_pct") is not None else "",
            "Invest_Amount": o.get("sub_amt", 0.0),
            "Invest_Coin": o.get("sub_coin", ""),
            "Target_Price": o.get("target_p", 0.0),
            "KnockOut_Price": "",
            "Est_Exercised_Payout": exe_payout_str or "",
            "Est_Unexercised_Payout": unexe_payout_str or "",
        })
    for o in api_discount_orders:
        open_earn_rows.append({
            "Account": o.get("account", "主帳戶"),
            "Category": "Discount Buy",
            "Product": o.get("pair", ""),
            "Order_Type": "Discount Buy",
            "Subscribe_Time": o.get("sub_dt", ""),
            "Settle_Time": o.get("settle_dt", ""),
            "Duration_Days": o.get("duration") or "",
            "APR_Pct": "",
            "Invest_Amount": o.get("sub_amt", 0.0),
            "Invest_Coin": o.get("sub_coin", ""),
            "Target_Price": o.get("strike_p", 0.0),
            "KnockOut_Price": o.get("knockout_p", 0.0),
            "Est_Exercised_Payout": "",
            "Est_Unexercised_Payout": "",
        })

    exported_paths = export_csv_reports(
        EXPORT_FOLDER,
        summary_rows,
        trade_history,
        futures_rows=futures_rows,
        options_rows=options_rows,
        open_earn_rows=open_earn_rows,
    )
    print(f"\n[匯出完成] 已輸出至 ./{EXPORT_FOLDER} ：")
    for ep in exported_paths:
        print(f"  - {ep}")

    dual_src_label = "幣安 API 即時同步" if dci_api_ok else "CSV 推算（已過濾到期訂單）"
    if open_dual_orders:
        print(f"\n=== 目前狀態為 Subscribed（持倉中）的雙幣訂單（{dual_src_label}）：{len(open_dual_orders)} 筆 ===")
        show_acc_prefix = len(resolved_accounts) > 1
        for o in open_dual_orders:
            acc_tag = f"[{o.get('account', '主帳戶')}] " if show_acc_prefix else ""
            sub_label = o["sub_dt"] if o.get("sub_dt") else "未提供"
            settle_label = o["settle_dt"] if o.get("settle_dt") else "未提供"
            dur_label = f"{o['duration']} 天" if o.get("duration") and o["duration"] > 0 else "未提供"
            apr_label = f"{o['apr_pct']:.2f}%" if o.get("apr_pct") is not None else "未提供"
            exe_payout_str, unexe_payout_str = calc_dual_estimated_payouts(o)
            print(
                f"  {acc_tag}申購 {sub_label} ｜ 結算 {settle_label} | "
                f"{o['product']} {o['order_type']} | {o['sub_amt']} {o['sub_coin']} @ {o['target_p']} | "
                f"天期 {dur_label} | APR {apr_label}"
            )
            if exe_payout_str and unexe_payout_str:
                print(
                    f"    └ 預估結算：若達標成交 -> {exe_payout_str} ｜ 若未達標原幣退回 -> {unexe_payout_str}"
                )
            elif unexe_payout_str:
                print(
                    f"    └ 預估結算：若達標成交 -> 無法估算 ｜ 若未達標原幣退回 -> {unexe_payout_str}"
                )
            else:
                print("    └ 預估結算：無法估算（缺少 APR 或天期資訊）")

    if api_discount_orders:
        print(f"\n=== 目前持倉中的折扣購買訂單（幣安 API 即時同步）：{len(api_discount_orders)} 筆 ===")
        show_acc_prefix = len(resolved_accounts) > 1
        for o in api_discount_orders:
            acc_tag = f"[{o.get('account', '主帳戶')}] " if show_acc_prefix else ""
            sub_label = o["sub_dt"] if o.get("sub_dt") else "未提供"
            settle_label = o["settle_dt"] if o.get("settle_dt") else "未提供"
            print(
                f"  {acc_tag}申購 {sub_label} ｜ 結算 {settle_label} | "
                f"{o['pair']} | {o['sub_amt']} {o['sub_coin']} @ 目標買入 {o['strike_p']} / 敲出 {o['knockout_p']}"
            )


if __name__ == "__main__":
    main()