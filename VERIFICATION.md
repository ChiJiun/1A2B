# VERIFICATION：每個宣稱的證據等級

等級定義見 `AGENTS.md` 第 4 節：E0 computed、E1 certified、E2 cross-verified、E3 reproducible、E4 formal。
一個值的等級 = min(上界, 下界)。最後更新：2026-12-04。

## 總表

| c | ab(5,c) | 上界等級 | 下界等級 | 值的等級 | 缺口 |
|---|---|---|---|---|---|
| 5 | 6 | E2 | E1 | E1 | 下界尚未由另一套工具檢查 |
| 6 | 6 | E2 | E1 | E1 | 同上 |
| 7 | 6 | E2 | E1 | E1 | 同上 |
| 8 | 7 | E2 | E2 | E2 | 第三支檢查器、CI |
| 9 | 7 | E2 | E2 | E2 | 第三支檢查器、CI |
| 10 | 7 | E2 | E2 | E2 | 第三支檢查器、CI |
| 11 | 7 或 8 | E2（≤ 8） | E1（≥ 7） | 未定 | 值本身未定 |

ab(5,5) = 6 與已發表的值一致（Jäger & Peczarski 2015）；這是外部佐證，不計入等級。

## 上界（策略樹）

| 宣稱 | certificate | 檢查紀錄 | 等級 |
|---|---|---|---|
| ab(5,5) ≤ 6 | `ab5/out/strategy_5_5.txt` | `ab5` 的 `verify_strategy.py`；`verify_ab.py`；`abverify upper` | E2 |
| ab(5,6) ≤ 6 | `ab5/out/strategy_5_6.txt` | 同上 | E2 |
| ab(5,7) ≤ 6 | `ab5/out/strategy_5_7.txt` | 同上 | E2 |
| ab(5,8) ≤ 7 | `ab5/out/strategy_5_8.txt` | 同上 | E2 |
| ab(5,9) ≤ 7 | `ab5/out/strategy_5_9.txt` | 同上 | E2 |
| ab(5,10) ≤ 7 | `ab5/out/strategy_5_10.txt`，JSON 版在 `ab5/out/xcheck/ab_5_10_upper_k7.json` | 同上 | E2 |
| ab(5,11) ≤ 8 | `ab5/out/strategy_5_11.txt` | `verify_strategy.py`；`verify_ab.py`（`abverify` 不支援 c = 11） | E2 |
| ab(5,c) ≤ 6、6、6、7、7（c = 5…9） | `ab-proof/results/ab_5_c/*.strategy.cert` | `ab5` 的 `verify_strategy.py` | E2 |
| ab(5,10) ≤ 8 | `ab-proof/results/ab_5_10/ab_5_10_upper_d8.strategy.cert` | 尚未登記 | E0 |

交叉檢查的 log：`ab5/out/xcheck/crosscheck_upper_bounds.log`、`ab5/out/xcheck/crosscheck_cpp_verifier.log`。

## 下界（反證 certificate）

| 宣稱 | certificate | 檢查紀錄 | 等級 |
|---|---|---|---|
| ab(5,5) ≥ 6 | `ab5/out/refutation_5_5_1A4B_k4.cert`（1A4B 類 45 個，4 手內解不完） | `ab5/out/verify_refutation_5_5_1A4B_k4.log` | E1 |
| ab(5,6) ≥ 6 | `ab5/out/refutation_5_6_0A4B_k4.cert`（0A4B 類 265 個） | `ab5/out/verify_refutation_5_6_0A4B_k4.log` | E1 |
| ab(5,7) ≥ 6 | `ab5/out/refutation_5_7_0A3B_k4.cert`（0A3B 類 640 個） | `ab5/out/verify_refutation_5_7_0A3B_k4.log` | E1 |
| ab(5,c) ≥ 6（c = 5、6、7） | `ab-proof/results/ab_5_c/*_lower_d5.refute.cert`（單一 `CAP` 節點） | 尚未登記；`CAP` 的正確性取決於檢查器重算的 capacity | E0 |
| ab(5,8) ≥ 7 | `ab5/out/refutation_5_8_0A3B_k5.merged.cert` | `verify_refutation.py`；`abverify lower`（21,876 capacity + 44,377 endgame） | E2 |
| ab(5,9) ≥ 7 | `ab5/out/refutation_5_9_0A3B_k5.cert` | `verify_refutation.py`；`abverify lower`（70,375 + 24,936） | E2 |
| ab(5,10) ≥ 7 | `ab5/out/refutation_5_10_0A2B_k5.cert` | `verify_refutation.py`；`abverify lower`（81,075 + 0） | E2 |
| ab(5,11) ≥ 7 | `ab5/out/refutation_5_11_0A2B_k5.cert` | `ab5/out/check_5_11_second_guess.log` | E1 |
| ab(5,c) ≥ 7（c = 8、9、10） | `ab-proof/results/ab_5_c/*_lower_d6.refute.cert` | 尚未由另一套工具檢查；同 lane 的檢查紀錄尚未登記 | E0 |

## 已登記的負面結果

| 搜尋 | 參數 | 結果 | 可推論 |
|---|---|---|---|
| `ab-proof` 找 (5,10) 的 7 手樹 | `--upper-beam 4`，12 執行緒，約 176 秒 | 未找到 | 無（beam 搜尋不是 exhaustive） |
| `ab-proof` 找 (5,10) 的 7 手樹 | `--upper-beam 4 --score entropy`，12 執行緒，約 121 秒 | 未找到 | 無 |
