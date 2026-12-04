# 1A2B — Exact worst-case complexity of five-peg Generalized AB games

Exact worst-case number of guesses for the Generalized AB game (Bulls and Cows, "1A2B") **without repetition**:
secrets and guesses are ordered `p`-tuples of distinct symbols out of `c`, every guess is answered with the full
`(A, B)` feedback, the strategy is adaptive, and the game ends only when the secret itself is guessed
(the winning guess is counted). `ab(p, c)` denotes the optimal worst-case number of guesses.

This repository holds the solvers, the lower-bound certificates, the strategy trees and the independent
checkers for the five-peg case, `p = 5`, `5 ≤ c ≤ 10`.

## 結果

| `c` | 碼數 `N` | `ab(5,c)` | 下界：第一手 `12345` 的哪個回應類解不完 | 上界 |
|---:|---:|:---:|---|---|
| 5 | 120 | **6** | 1A4B 類（45 個）4 手內解不完 | 6 手策略樹 |
| 6 | 720 | **6** | 計數：5 手最多解 700 個 | 6 手策略樹 |
| 7 | 2,520 | **6** | 0A3B 類（640 個）4 手內解不完 | 6 手策略樹 |
| 8 | 6,720 | **7** | 0A3B 類（1,920 個）5 手內解不完 | 7 手策略樹 |
| 9 | 15,120 | **7** | 0A3B 類（3,840 個）5 手內解不完 | 7 手策略樹 |
| 10 | 30,240 | **7** | 0A2B 類（7,800 個）5 手內解不完 | 7 手策略樹 |
| 11 | 55,440 | 7 或 8 | 0A2B 類（15,600 個）5 手內解不完 | 8 手策略樹 |

這些是電腦輔助的結果：下界來自 sound pruning 下的 exhaustive search 所輸出的 certificate，上界是明確的策略樹；
兩者都由不共用程式碼的檢查器重新驗證（見下表）。目前沒有任何一格有完整的 proof assistant 證明。
`ab(5,5)` 與文獻值一致；`c = 6,…,10` 的值在有限的文獻搜尋中沒有找到已發表的結果（細節見 `ab5/AB5_report.md` §9）。

## 誰檢查了什麼

`ab5`、`ab59` 是一套工具（C solver＋Python 檢查器）；`ab-proof` 是另一套獨立實作（Rust）；
`verifier/verify.cpp` 與 `ab-independent-verifier/verify_ab.py` 是只讀 certificate、不含搜尋的獨立檢查器。

| 項目 | 檢查器 | 結果 |
|---|---|---|
| `ab5` 的策略樹，`c = 5,…,10` | `ab5/src/verify_strategy.py`、`verify_ab.py`、`abverify upper` | 三者一致：最壞 6、6、6、7、7、7 手 |
| `ab5` 的 8 手策略樹，`c = 11` | `ab5/src/verify_strategy.py`、`verify_ab.py` | 最壞 8 手 |
| `ab-proof` 的策略 certificate，`c = 5,…,9` | `ab5/src/verify_strategy.py`（轉換記號後） | 最壞 6、6、6、7、7 手 |
| `ab5` 的下界 certificate，`c = 8, 10` | `ab5/src/verify_refutation.py`、`abverify lower` | 兩者皆 VERIFIED |
| `ab5`／`ab59` 的下界 certificate，`c = 9` | `ab59/src/verify_refutation.py`、`abverify lower` | 兩者皆 VERIFIED |
| 下界，`c = 5, 6, 7` | `ab5/src/verify_refutation.py`（剩 4 手的格式） | 通過；尚未由另一套工具交叉驗證 |
| 下界，`c = 11`（`ab ≥ 7`） | `abpc`，加一項不使用對稱性的獨立驗算 | 單一實作 |
| `ab-proof` 的下界 certificate（`ab-proof/results/`） | — | 尚未由另一套工具交叉驗證 |

交叉驗證的輸出在 `ab5/out/xcheck/`。`ab-proof/results/` 目前沒有 `c = 10` 的上界 certificate；
`ab5/out/xcheck/ab_5_10_upper_k7.json` 是同一棵 7 手樹轉成 `verify_ab.py` 輸入格式的版本，已通過該檢查器。

## 目錄

| 路徑 | 內容 |
|---|---|
| `ab5/` | 一般 `AB(p,c)` solver `src/abpc.c`、檢查器、`c = 8, 9, 10` 的下界 certificate、`c = 5,…,11` 的策略樹；報告 `AB5_report.md`（一般引理、`p = 5` 的結果、與 `p = 2, 3, 4` 的比較、猜想） |
| `ab59/` | 第一個 benchmark `AB(5,9)` 的專用程式、certificate 與報告 `AB59_report.md` |
| `ab-proof/` | Rust 實作：`ab-core`、`ab-solver`、`ab-verifier`，以及它自己的 certificate（`results/`） |
| `ab-independent-verifier/` | 獨立的 certificate 檢查器（Python、Rust）與 Lean 4 專案 `ABVerify` |
| `verifier/` | C++ 檢查器 `verify.cpp` 與 Lean 4 專案 `ABGame` |

各目錄的 README 與報告說明自己的格式、執行方式與信任邊界。

## 快速重驗

```sh
# 上界：對全部 secret 重播策略樹（純 Python）
python3 ab5/src/verify_strategy.py 5 10 ab5/out/strategy_5_10.txt

# 上下界：獨立的 C++ 檢查器
g++ -std=c++17 -O3 -fopenmp verifier/verify.cpp -o abverify
./abverify upper 9 ab5/out/strategy_5_9.txt 7
./abverify lower 8 ab5/out/refutation_5_8_0A3B_k5.merged.cert 0A3B      # 2 核約 15 分鐘

# c = 10 的檔案把第 10 個 symbol 寫成 A；abverify 需要逗號格式，先轉換
python3 ab5/src/convert_certs.py tree2commas ab5/out/strategy_5_10.txt strategy_5_10.commas.txt
./abverify upper 10 strategy_5_10.commas.txt 7
python3 ab5/src/convert_certs.py cert2refuted ab5/out/refutation_5_10_0A2B_k5.cert r10.cert commas
./abverify lower 10 r10.cert 0A2B
```

## 範圍與限制

- 只處理不可重複、完整 `(A,B)` feedback、exact worst-case。可重複 symbol、部分 feedback 等變體不在範圍內；
  average-case 是下一階段。
- 策略樹只保證最壞手數，沒有對平均手數做最佳化。
- `c = 11` 目前只有上下界（7 或 8）。
- 觀察到的規律（例如 `p = 3, 4, 5`、`p ≤ c ≤ 2p` 時 `ab(p,c) = p + 1 + ⌊(c − p)/3⌋`）是猜想，
  在 `(3,8)`、`(4,12)` 已知不成立；見 `ab5/AB5_report.md` §5。

## License

MIT，見 `LICENSE`。
