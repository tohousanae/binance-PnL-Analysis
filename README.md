# 幣安損益與持倉成本分析工具（`main.py`｜單 CSV 極簡版）

本工具採用「**幣安唯讀 API 即時校準** ＋ **單一交易流水報表（CSV／ZIP）成本帳本**」雙軌架構，**免安裝任何第三方套件**（純 Python 3 內建標準庫），支援**主帳戶與多子帳戶彙總**，並內建**跨語系、跨時區自動防呆去重**與**單流水雙向配對成本重播引擎**。

> **資安與隱私保障**
> * **100% 本地運算**：所有計算皆在您的個人電腦本地執行，API 金鑰僅保存在本地 `secrets.json`，絕不會上傳至任何外部伺服器。
> * **純讀取零風險**：程式僅需「允許讀取」權限，完全無法進行下單交易、內部劃轉或提幣操作。

---

## 核心支援範圍與單 CSV 架構亮點

升級為**單 CSV 極簡架構**後，您**只需匯出「全部交易流水（資金流水）」單一報表**，無需再額外申請雙幣投資、雙幣 RFQ 或折扣購買 CSV（大幅節省每月 100 份生成配額）。本工具已涵蓋幣安網頁版與 App 絕大多數業務：

| 幣安業務分類 | 支援細項（繁中 `zh-TC` ／ 簡中 `zh-CN` ／ 英文 `en`） | 計算與帳務處理方式 |
| :--- | :--- | :--- |
| **現貨與交易機器人** | 現貨市價／限價、閃兌（Convert）、現貨網格、現貨馬丁格爾、再平衡機器人、定投（Auto-Invest）、小額資產兌換 BNB（Dust Convert） | 自動合併買入、花費與手續費三腿流水（內扣手續費自動折減實拿數量）；閃兌支援 `±3 秒` 跨列配對；小額兌換 BNB 自動將多幣成本轉移至 BNB。 |
| **進階理財（單 CSV 配對）** | 雙幣投資（Dual Investment）、雙幣投資 RFQ（大額投資）、折扣購買（`折扣購買 / 折扣买币 / Discount Buy`） | **直接從交易流水自動配對「申購扣款」與「到期結算入帳」**，完整支援未達標原幣領息、低買／高賣換幣，以及折扣購買「50% 買幣＋50% 退還穩定幣」拆分；進行中訂單透過 API 即時同步並快取目標價與 APR。 |
| **賺幣與鏈上收益** | 賺幣活期（Simple Earn Flexible）、賺幣定期（Simple Earn Locked）、鏈上收益（`鏈上收益 / 链上赚币 / On-Chain Yields`）、`WBETH` / `BNSOL` 質押 | 自動過濾現貨 `LDxxx` 憑證避免重複計算；`ETH → WBETH` 等跨幣種質押兌換自動繼承原始買入均價；每日利息自動歸入免費幣息攤低損益兩平價。 |
| **合約、槓桿與期權** | U本位／幣本位合約（Futures）、全倉／逐倉槓桿（Cross & Isolated Margin）、歐式期權（Options） | 合約與期權損益獨立統計，不干擾現貨均價；槓桿帳戶透過 API 僅計入扣除借款與應計利息後的**自有淨權益（`netAsset`）**。 |
| **借貸、支付與活動** | 質押借幣（Crypto Loans）、C2C／法幣買幣、充提幣、Binance Pay、禮品卡、紅包／Crypto Box、Launchpool、Megadrop、HODLer 空投、幣安廣場打賞 | 自動略過借幣／還款本金避免誤算成本；空投與活動獎勵自動計入免費幣息；C2C 與外部充幣支援手動填入美金成本。 |
| **多帳戶與三語去重** | 主帳戶 ＋ 多子帳戶（Sub-accounts）、繁中／簡中／英文報表混用 | 自動統一帳戶分類、將英文 `UTC` 時間轉為 `UTC+8`，並剔除重疊日期的重複紀錄（同時保留網格同秒多筆真實成交）。 |

---

## 一、首次建檔與快速啟動（只需設定一次）

### 1. 準備執行環境（0 安裝）

1. 確認電腦已安裝 **Python 3**（無需執行任何 `pip install` 指令）。
2. 將 `main.py` 放入獨立資料夾中，開啟終端機（Windows 可用 CMD / PowerShell，Mac 可用終端機）切換至該資料夾，執行一次程式以自動建立 `./import`、`./export` 與設定範本 `secrets.example.json`：
   - **Windows**：`python main.py`
   - **macOS / Linux**：`python3 main.py`

### 2. 設定幣安唯讀 API 與個人偏好（`secrets.json`）

1. 複製資料夾內的 `secrets.example.json` 並改名為 **`secrets.json`**。
2. 前往幣安網頁版 **【個人資料 / 个人资料 / Profile】→【帳戶 / 账户 / Account】→【API 管理 / API Management】**，建立一組僅勾選 **「允許讀取 / 允许读取 / Enable Reading」** 的 API Key（或直接選擇建立「**稅務報表 API / 税务报表 API / Tax Report API**」，系統會自動鎖定為純讀取權限）。
3. 將 Key 與 Secret 填入 `secrets.json`，並將 `USE_BINANCE_API` 設為 `true`：

```json
{
  "BINANCE_API_KEY": "貼上你的主帳戶唯讀 API Key",
  "BINANCE_API_SECRET": "貼上你的主帳戶唯讀 API Secret",
  "USE_BINANCE_API": true,
  "ONLY_ACTIVE_COINS": true,
  "FIAT_BUY_COST_OVERRIDES": {},
  "FALLBACK_PRICES": {},
  "BOT_OR_EXTRA_HOLDINGS": {},
  "ACCOUNTS": []
}