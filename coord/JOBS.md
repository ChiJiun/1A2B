# JOBS：長時間工作登記

規則見 `AGENTS.md` 第 6 節。先登記再啟動；只改自己的那一筆。時間用台北時間。

- 執行緒預算：全機同時最多 10 條。8 條以上的重 job 同時只能有一個。
- 狀態：`queued`、`running`、`done`、`failed`、`timeout`、`killed`、`stale?`

## 執行中與排隊

| Job id | Lane | 任務 | 地點 | 執行緒 | 開始 | Timeout | PID | 狀態 | Run 目錄 |
|---|---|---|---|---|---|---|---|---|---|
| （目前無執行中或排隊中的 job） | | | | | | | | | |

## 單筆格式（複製後填寫，放到「紀錄」最上面）

```
### <YYYYMMDD-HHMM>-<lane>-<slug>
- 任務：T?
- 地點：本機｜雲端
- 指令：<完整指令>
- 執行緒／預估記憶體：
- 開始／timeout：
- PID：
- Run 目錄：<lane 目錄>/runs/<job id>/
- 原始碼：commit <hash>，未 commit 修改：有｜無
- 執行檔 SHA-256：
- 狀態：running
- 結束／exit code：
- 結論（一句）：
- 輸出檔與 SHA-256：
```

## 紀錄（新的在上）

### 20261204-2114-B-verify-ab58-59-lower
- 任務：T9
- 地點：本機
- 指令：`ab-verifier.exe verify-lower results/ab_5_9/ab_5_9_lower_d6.refute.cert --threads 8` 接續 `verify-lower results/ab_5_8/ab_5_8_lower_d6.refute.cert --threads 8`（執行檔已複製至 run 目錄）
- 執行緒／預估記憶體：8 執行緒／< 64 MB
- 開始／timeout：2026-12-04 21:16／1800s
- PID：57912
- Run 目錄：`ab-proof/runs/20261204-2114-B-verify-ab58-59-lower/`
- 原始碼：commit `11b083f`，未 commit 修改：有
- 執行檔 SHA-256：`9081a872e557692d5719076be3b5e4dd385804bdccb4f0484769ecab3e0fcf96`
- 狀態：done
- 結束／exit code：2026-12-04 21:29／0
- 結論（一句）：兩份反證憑證皆以 8 執行緒通過 `ab-verifier verify-lower`（`ab_5_9_d6` 81.46s、`ab_5_8_d6` 684.62s），log 已升格至 `ab-proof/results/verify_logs/`
- 輸出檔與 SHA-256：`ab-proof/results/verify_logs/verify_lower_ab_5_9_d6.log`（`99bf136774f0fbe6656e13d5f43e481de750568fd7cfd83f320f431ae66c7886`）、`ab-proof/results/verify_logs/verify_lower_ab_5_8_d6.log`（`0b1051167763a30936d62b131f3dc58f6348170d10c0426dded8b4bf7f73fe95`）

以下記錄為 2026-12-04 早期本機計算（當時尚未建立 `runs/` 目錄）之補登：

### 20261204-1407-B-ab510-upper-d7-entropy（補登）
- 任務：T1
- 地點：本機
- 指令：`ab-solver.exe solve --p 5 --c 10 --threads 12 --mode upper --depth 7 --upper-beam 4 --score entropy`
- 狀態：done
- 結論：約 121 秒，未找到 7 手樹（beam 搜尋，不能推論不存在）

### 20261204-1350-B-verify-ab58-lower-d6（補登）
- 任務：T9
- 地點：本機
- 指令：`ab-verifier.exe verify-lower ab-proof/results/ab_5_8/ab_5_8_lower_d6.refute.cert --threads 12`
- 執行緒／預估記憶體：12 執行緒
- 狀態：done
- 結論：527.58 秒，驗證通過（branch=32, cap=21527, base3=44449），當時未存獨立 log 檔，將於 T9 正式補存
- 輸出檔：驗證對象 `ab-proof/results/ab_5_8/ab_5_8_lower_d6.refute.cert`，SHA-256 `18e23effd5d93798ed8073779d55dced3d38a608b6a24a179b7f8b20433e1b1c`

### 20261204-1346-B-ab510-upper-d7（補登）
- 任務：T1
- 地點：本機
- 指令：`ab-solver.exe solve --p 5 --c 10 --threads 12 --mode upper --depth 7 --upper-beam 4`
- 狀態：done
- 結論：約 176 秒，未找到 7 手樹；meta 檔已被後一次執行覆寫

### 20261204-1344-B-ab510-upper-d8（補登）
- 任務：T1
- 地點：本機
- 指令：`ab-solver.exe solve --p 5 --c 10 --threads 12 --mode upper --depth 8 --upper-beam 4`
- 狀態：done
- 結論：約 4 秒，找到 8 手樹，38,995 個節點
- 輸出檔：`ab-proof/results/ab_5_10/ab_5_10_upper_d8.strategy.cert`，SHA-256 `4736c6351c9bc1b07370d61c360103aba5e1d3bd04917d6577e152ae09055d97`

### 20261204-1334-B-ab510-upper-d7-beam16（補登）
- 任務：T1
- 地點：本機
- 指令：`ab-solver.exe solve --p 5 --c 10 --threads 12 --mode upper --depth 7 --upper-beam 16`
- 執行緒／預估記憶體：12 執行緒／20.01 MB
- 狀態：done
- 結論：586.30 秒，探索 304,655 狀態，18/19 首猜分支解出、僅 `0A2B` 未找到（beam 搜尋，不能推論不存在）

### 20261204-1226-B-ab58-lower-d6（補登）
- 任務：AB(5,8) 下界
- 地點：本機
- 指令：`ab-solver.exe solve --p 5 --c 8 --threads 12 --mode lower --depth 6 --leaf-depth 3`
- 執行緒／預估記憶體：12 執行緒／17.42 MB
- 狀態：done
- 結論：1530.81 秒，證得 AB(5,8) ≥ 7（55,383 狀態，35 節點）
- 輸出檔：`ab-proof/results/ab_5_8/ab_5_8_lower_d6.refute.cert`，SHA-256 `18e23effd5d93798ed8073779d55dced3d38a608b6a24a179b7f8b20433e1b1c`

### 20261204-1214-B-ab59-lower-d6（補登）
- 任務：AB(5,9) 下界
- 地點：本機
- 指令：`ab-solver.exe solve --p 5 --c 9 --threads 12 --mode lower --depth 6 --leaf-depth 3`
- 執行緒／預估記憶體：12 執行緒／22.98 MB
- 狀態：done
- 結論：112.28 秒，證得 AB(5,9) ≥ 7（21,640 狀態，33 節點）；緊接以 `ab-verifier` 驗畢（105.76 秒）
- 輸出檔：`ab-proof/results/ab_5_9/ab_5_9_lower_d6.refute.cert`，SHA-256 `a06394e425d6250ba5635130a654d2b1edad30dd6fecc8b078ca733fb26f7fab`
