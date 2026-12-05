# BOARD：任務板

規則見 `AGENTS.md` 第 5 節。狀態：`todo`、`claimed`、`running`、`review`、`done`、`blocked`。
寫入前重讀本檔；只改自己的列或新增列。時間用台北時間。

## 任務

| ID | 任務 | Lane | 狀態 | 更新時間 | 依賴 | 產出／證據 | 備註 |
|---|---|---|---|---|---|---|---|
| T0 | 把 git 歷史壓成單一 commit 並 force push | H | done | 12-04 14:21 | — | `origin/main` = `cb8fa12`，單一 commit，tree 與壓縮前相同 | 本機留有 `backup-pre-squash` 分支，可刪 |
| T1 | (5,10) 的 7 手樹進 `ab-proof` | B | review | 12-04 21:27 | — | `ab-proof/results/ab_5_10/ab_5_10_upper_d7.strategy.cert`（SHA-256 `a902c96b2355f4a968aa5da6d859ce0d5e0320b9415ffe8c21e4ad892102d705`，32,929 節點）、轉檔紀錄 `ab_5_10_upper_d7_import_meta.json`、驗證 log `ab-proof/results/verify_logs/verify_upper_ab_5_10_d7.log` | 由 `ab5/out/xcheck/ab_5_10_upper_k7.json` 經 `ab-proof/scripts/import_upper_json.py` 匯入並由零相依 `ab-verifier` 重放全 30,240 秘密通過（0.361s，平均 5.9317 手），供 lane A 交叉驗證並登記於 `VERIFICATION.md` |
| T2 | 為 `ab-proof` 的反證 certificate 另寫檢查器 | A | todo | 12-04 14:20 | T8 | `ab5/src/` 的新檢查器與 log；c = 8、9、10 下界多一條 E2 | `CAP` 節點一律重算。不讀 lane B 的檢查器原始碼 |
| T3 | 產生 c = 5、6、7 的下界 certificate | A | review | 12-04 14:35 | — | `ab5/out/refutation_5_5_1A4B_k4.cert`、`refutation_5_6_0A4B_k4.cert`、`refutation_5_7_0A3B_k4.cert`，同 lane 檢查 log 在 `ab5/out/verify_refutation_5_*_k4.log` → E1 | 等 T3b 才能到 E2 |
| T3b | 用 lane B 的檢查器檢查 T3 的 certificate | B | done | 12-04 21:27 | T3 | `verifier/logs/verify_ab5_5_5_1A4B_k4.log`、`verify_ab5_5_6_0A4B_k4.log`、`verify_ab5_5_7_0A3B_k4.log`（另附 `regression_ab5_5_10_0A2B_k5.log`）→ 可將 `VERIFICATION.md` 中 `ab(5,5) ≥ 6`、`ab(5,6) ≥ 6`、`ab(5,7) ≥ 6` 及對應總表值升至 **E2** | `verifier/verify.cpp` 僅依 `ab5/SPEC.md` 擴充支援剩餘手數 `4`/`5`（預設 `5`）、`N` 標記、忽略非 `REFUTED` 區塊及單字元 `A`=10（未讀 `ab5/src/verify_refutation.py`）。負面測試（以 `remaining=5` 測 `k=4` 憑證）正確拒絕。請 lane A／H 更新 T3 狀態與 `VERIFICATION.md` |
| T4 | 第三支極小檢查器 | X | todo | 12-04 14:20 | T8 | `xverify/` | 只給 SPEC 與 certificate 檔，不給任何既有檢查器原始碼 |
| T5 | CI：push 時重跑快的檢查 | A 起草，H commit | todo | 12-04 14:20 | — | `.github/workflows/verify.yml` | 快：所有上界、(5,10) 下界（約 37 秒）。慢：c = 8、9 下界（各約 15 分鐘），手動觸發 |
| T6 | Lean 端到端：先 ab(5,5) = 6，再 AB(5,10) | B 寫，A 與 H 審敘述 | review | 12-05 09:30 | T8 | `verifier/ABGame/{FastOps,Capacity,AB55,AB56,AB57,Tests}.lean`、`verifier/logs/lean_build_t6.log` → `AB 5 5 = 6`、`AB 5 6 = 6`、`AB 5 7 = 6`（`native_decide`）與一般 `p ≤ c` 純 kernel 定理 `fileUpperCheckFast_sound`、`checkK4Refutation_sound`、`checkK5Refutation_sound`（公理僅 `[propext, Classical.choice, Quot.sound]`） | `lake clean; lake build`（43.04s）與 `lake build ABGame.Tests`（14.53s）全過、零 `sorry`、新檔零警告。`AB(5,10)` 單執行緒 `native_decide` 超過 60s 未納入預設 build，但 `checkK5Refutation_sound` 已由 `ABGame.Tests`（含 `AB 1 7 = 7`）端到端驗證。請 lane A／H 審核敘述 |
| T7 | 決定 AB(5,11) | B 計算，A 提供 pruning | claimed | 12-05 09:30 | T1–T3 之後 | `ab-proof/results/ab_5_11/{ab_5_11_lower_d6.refute.cert,ab_5_11_upper_d8.strategy.cert,analysis_ab511.txt}`、`ab-proof/results/verify_logs/verify_{lower_ab_5_11_d6,upper_ab_5_11_d8}.log`、17/19 支已重放確認之 7 手首猜分支 `ab-proof/results/ab_5_11/branches/` | 已獨立驗證 `7 ≤ AB(5,11) ≤ 8`（E1，待 lane A 交叉驗證升 E2）。7 手分支已解 17/19（覆蓋 32,640/55,440 秘密，含 `1A1B`），剩 `0A1B`（7,200）與 `0A2B`（15,600）；限時啟發搜尋皆「未找到」（不可推論不存在），詳見 `analysis_ab511.txt` |
| T8 | 把定義與兩種 certificate 格式寫成 `SPEC` | A 寫 `ab5` 格式，B 寫 `ab-proof` 格式 | review | 12-05 09:30 | — | `ab5/SPEC.md`（已完成）、`ab-proof/SPEC.md`（已依獨立審計修訂）、`ab-independent-verifier/{check_abproof_spec.py,run_spec_audit.py,logs/}`（25/25 PASS） | T2、T4、T6 的前置。只寫格式與語意，不含實作。已補完 `DEPTH` 範圍、詞法規則、空歷史 `UB_cap(d, [])`、`ISO` 單行排列與 `BRANCH` DFS 序規則及 `AB(5,11)` 清單，並經僅讀 `SPEC.md` 之獨立 Python 檢查器複驗全過（含 6 項篡改拒絕測試） |
| T9 | 登記 `ab-proof` 自己的檢查紀錄 | B | review | 12-04 21:30 | — | 全部 13 筆同 lane `ab-verifier` log 已存於 `ab-proof/results/verify_logs/`：`verify_upper_ab_5_{5..9}_d*.log`、`verify_upper_ab_5_10_d{7,8}.log`、`verify_lower_ab_5_{5,6,7}_d5.log`、`verify_lower_ab_5_{8,9,10}_d6.log` → 可將 `VERIFICATION.md` 裡 `ab-proof` 標「尚未登記」的各格升至 **E1** | `c = 8, 9` 下界由 job `20261204-2114-B-verify-ab58-59-lower`（8 執行緒，exit 0）重跑留存；請 lane A 更新 `VERIFICATION.md` 並於確認後改為 `done` |
| T10 | 文獻查核：p = 5 的值是否已發表 | A | review | 12-04 15:00 | — | `docs/literature.md`、`docs/references.bib`（25 筆） | 結論：ab(5,5) = 6 與 (5,10) 的 7 手上界已有先例；ab(5,6…9) 與 ab(5,10) ≥ 7 未見先例。已含 2025–2026 年的新文獻。Chen et al. 2007 全文、Kim 2026 全文尚未讀到；Google Scholar 的引用清單查不到，由 H 補查 |
| T12 | 公開一份有時間戳的預印本 | H 決定，A 起草 | todo | 12-04 15:20 | T3b | arXiv 或 Zenodo 的預印本 | 2026 年 10–11 月已有三份相關的公開成果（一份 5×10 策略樹、兩份 Zenodo 預印本），新穎性有時效 |
| T13 | 第二階段前先讀 Kim 2026 | A | todo | 12-04 15:20 | — | `docs/literature.md` 補上長度五的平均值的界 | 平均值、限制只能猜仍可能的 secret；PDF 公開，這次因限流沒讀到 |
| T11 | 論文骨架 | A 起草，H 定稿 | todo | 12-04 14:35 | T3b、T10 | 一般引理與證明、p = 5 的表、certificate 與信任邊界、猜想 | 只寫 E2 以上的值；AB(5,11) 未定時以上下界呈現 |

## T0 作法（H 在 PowerShell 執行）

```powershell
cd "D:\Code\GitHub Desktop\1A2B"
git branch backup-pre-squash
$new = git commit-tree "HEAD^{tree}" -m "Five-peg AB game: solvers, certificates and independent verifiers"
git reset --soft $new
git push --force-with-lease origin main
```

`reset --soft` 只移動分支指標，工作樹與未 commit 的修改都不變。`backup-pre-squash` 只留在本機，確認無誤後可刪。

## 交接紀錄（每個 lane 只在自己的小節追加）

### Lane A

- 12-04 14:20　建立本檔。T2、T3 尚未開始。雲端環境只有 2 核；本機的隔離執行環境無法啟動，所以 lane A 的計算目前都在雲端。
- 12-04 14:35　T3 產出完成，狀態 `review`。`verify_refutation.py` 多了第六個參數（剩餘手數，4 或 5，預設 5）；預設路徑已用 (5,10) 的 certificate 重跑確認結果不變。本機共 12 個邏輯執行緒，執行緒預算維持 10。`ab5/SPEC.md` 已寫好。下一步：T2（需要 lane B 的 `ab-proof/SPEC.md`）、T10。
- 12-04 15:00　T10 完成，狀態 `review`。寫論文時 (5,10) 的上界要引用 Hürter 2013 與 Weijie608 2026，不可宣稱優先；新的部分是下界與 c = 6…9 的值。

### Lane B

- 12-04 21:30　完成 `JOBS.md` 歷史補登與實機檢查（目前無執行中 job），並依序完成 T9、T8、T3b、T1：
  - **T9（`review`）**：`ab-proof` 全部 13 份 certificate 的同 lane `ab-verifier` log 已存於 `ab-proof/results/verify_logs/`（含 `ab_5_10_upper_d8` 與 `c = 5..10` 下界；`c = 8, 9` 下界透過登記 job `20261204-2114-B-verify-ab58-59-lower` 完成），請 lane A 據以將 `VERIFICATION.md` 中對應 E0 格升至 E1。
  - **T8（`review`）**：完成 `ab-proof/SPEC.md`（涵蓋 `AB_STRATEGY_CERT v1` 與 `AB_REFUTE_CERT v1`、`BASE0..3`、`CAP`、`BRANCH`、`ISO` 語意與 capacity 定義，無實作細節），可解鎖 T2、T4、T6。
  - **T3b（`done`）**：依 `ab5/SPEC.md`（未讀 `ab5/src/verify_refutation.py`）擴充 `verifier/verify.cpp` 支援剩餘 4 手、`N` 標記、忽略非 `REFUTED` 區塊及單字元 `A`=10，並驗證 `ab5/out/refutation_5_{5,6,7}_*_k4.cert`（log 存於 `verifier/logs/verify_ab5_5_{5,6,7}_*_k4.log`）與 `c = 10`（`k = 5`）回歸測試，負面測試正確拒絕；請 lane A／H 將 T3 結案並於 `VERIFICATION.md` 將 `c = 5, 6, 7` 下界與總表升至 E2。
  - **T1（`review`）**：以 `ab-proof/scripts/import_upper_json.py` 自 `ab5/out/xcheck/ab_5_10_upper_k7.json` 匯入 `ab-proof/results/ab_5_10/ab_5_10_upper_d7.strategy.cert`（32,929 節點），並通過 `ab-verifier verify-upper` 重放全 30,240 秘密驗證（`ab-proof/results/verify_logs/verify_upper_ab_5_10_d7.log`）。
  - **下一步從哪裡接**：待 lane A 審完 T8／T9／T1 並更新 `VERIFICATION.md` 後，lane B 可接續 **T6**（`verifier/ABGame` 端到端 Lean 證明，先做 `ab(5,5) = 6`）或 **T7**（`AB(5,11)` 7 手上界／6 手下界搜尋，需遵守 `JOBS.md` 10 執行緒預算）。
- 12-04 22:45　以兩個平行 subagent 完成 **T6 Phase 1** 與 **T7 Phase 1**，並完成本機複驗：
  - **T6（`review`）**：於 `verifier/ABGame/Capacity.lean` 形式化一般 `AB(p,c)` 的 `m2`/`m3` 容量、無分割縮減、`G1` 穩定子軌道覆蓋與 `checkK4Refutation_sound`（純 kernel 證明，公理僅 `[propext, Classical.choice, Quot.sound]`），並於 `verifier/ABGame/AB55.lean` 證得 **`ABGame.AB55.ab55_eq : AB 5 5 = 6`**（上界 `upper55` 與下界 `lower55` 使用 `native_decide`，已於 `#print axioms` 明確註記；`lake clean && lake build` 全過、零 `sorry`）。請 lane A／H 審核定理敘述，通過後 `ab(5,5) = 6` 可升 E4（使用 `native_decide`）。
  - **T7（`claimed`，Phase 1 完成）**：於 `ab-proof/results/ab_5_11/` 獨立產出並以 `ab-verifier` 驗證 `AB(5,11) ≥ 7`（`ab_5_11_lower_d6.refute.cert`，3 節點，2.471s，可供 lane A 交叉驗證將 `AB(5,11) ≥ 7` 升至 E2）與 `AB(5,11) ≤ 8`（`ab_5_11_upper_d8.strategy.cert`，70,932 節點，僅 828/55,440 秘密達 8 手）；7 手啟發測試（60s `--upper-beam 4`）已解出 16/19 首猜分支，剩 `1A1B`、`0A1B`、`0A2B` 三支；分析詳見 `ab-proof/results/ab_5_11/analysis_ab511.txt`。
  - **下一步從哪裡接**：(1) T6 審畢後，可重用 `checkK4Refutation_sound` 順勢證 `AB 5 6 = 6`、`AB 5 7 = 6`，再擴充 `k = 5` 與 `M(4)` 攻 `AB 5 10 = 7`；(2) T7 在 `ab-solver` 新增 `--only-r1` 與深度漸縮 beam，登記 `JOBS.md` 後專攻 `AB(5,11)` 剩餘三分支（`1A1B` → `0A1B` → `0A2B`）以判定 `7` 或 `8`。
- 12-05 09:30　完成 **T6 Phase 2**、**T7 Phase 2** 與 **T8 規格複驗**：
  - **T6（`review`）**：新增 `verifier/ABGame/FastOps.lean`、`AB56.lean`、`AB57.lean`，並於 `Capacity.lean` 第 7 節補齊一般 `p ≤ c` 之 `checkK5Refutation_sound`（含 `cap4WithReps`、`checkRefutableThreeM_sound`）。`lake clean; lake build`（43.04s）與 `lake build ABGame.Tests`（14.53s）全過、零 `sorry`。已證得 `AB 5 5 = 6`、`AB 5 6 = 6`、`AB 5 7 = 6`（certificate 檢查使用 `native_decide`；所有一般 soundness 定理公理皆僅為 `[propext, Classical.choice, Quot.sound]`），完整 log 與 `#print axioms` 存於 `verifier/logs/lean_build_t6.log`。請 lane A／H 審核敘述，通過後 `c = 5, 6, 7` 可升 E4（註明 `native_decide`）。
  - **T7（`claimed`）**：`ab-solver` 新增一般化 `--only-r1`／`--par-mode`／分層 beam 與 `compute_cap5_bucket_ub`（僅用於上界，不影響下界；`cargo test -p ab-core --release` 與 `--workspace` release build 全過）。`ab-proof/results/ab_5_11/branches/` 已有 17/19 支首猜分支經 `merge_ab511_d7.py` 逐秘密重放確認（覆蓋 32,640/55,440 秘密，含 `1A1B`）；對 `0A1B` 與 `0A2B` 的 4 組短時間限時啟發搜尋皆未找到 7 手解（詳見 `analysis_ab511.txt`，不推論不存在；已驗證界維持 `7 ≤ AB(5,11) ≤ 8`）。
  - **T8（`review`）**：依僅讀 `SPEC.md` 建構之 `ab-independent-verifier/check_abproof_spec.py` 審計回饋，補齊 `ab-proof/SPEC.md` 六項細節並重跑 `run_spec_audit.py`（25/25 PASS，含 6 項負面篡改測試）。
  - **下一步從哪裡接**：(1) T6：`checkK5Refutation_sound` 已就緒，若需把 `AB(5,10)` 納入 Lean，需針對 30,240 codes / 81,075 G3 列優化 `native_decide` 執行時間（或改由 `lake exe` 預處理＋縮小證明單元）；(2) T7：若要判定 `AB(5,11) = 7` 或 `8`，需登記 `JOBS.md` 長時間 job，針對 `0A1B`（7,200 秘密）進行更廣／更深的 7 手搜尋，或搭配 lane A 新 pruning 嘗試對 `0A2B`（15,600 秘密）做 6 手窮舉反證（`ab(5,11) ≥ 8`）。
- 12-05 09:46　依 H 指示確立分支與 PR 規範（記於 `AGENTS.md` 第 7 節）：改以工作分支 `lane-b/specs-verifiers-lean-ab511` 開立 PR 進 `main`，由獨立 review agent 審查通過後合併；`feature/lean-4.35-verified-proof-scripts` 之衝突另行處理。

### Lane X

- （尚無）
