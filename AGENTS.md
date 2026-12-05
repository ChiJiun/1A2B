# AGENTS.md：1A2B 專案的 agent 規則

給所有在這個資料夾工作的 AI agent。每個工作階段開始時依序讀：本檔 → `coord/BOARD.md` → `coord/JOBS.md` → `VERIFICATION.md`。
規則與使用者當下的指示衝突時，以使用者為準，並在 BOARD 記一行。

## 1. 專案範圍

- 目標：無重複的 Generalized AB game AB(p,c) 的 exact worst-case 手數；必須實際猜中 secret 才算結束。
- 目前階段：p = 5。c = 5…10 已有值，AB(5,11) 未定（7 或 8）。
- 不做：允許重複的變體、partial feedback。average-case 留到第二階段。
- 定義、引理、pruning 一律寫成一般 AB(p,c) 形式；只對特定 (p,c) 成立的敘述要標明【專屬】。

## 2. Lane（誰做什麼、能寫哪裡）

| Lane | 執行者 | 可寫的目錄 | 工作 |
|---|---|---|---|
| A | Claude | `ab5/`、`ab59/`、`docs/` | C solver、Python 檢查器、為 lane B 的 certificate 另寫檢查器、審 Lean 定理敘述、維護 `VERIFICATION.md` |
| B | Antigravity 裡的 Gemini | `ab-proof/`、`ab-independent-verifier/`、`verifier/` | Rust solver、C++／Python 檢查器、Lean 專案、本機的重計算 |
| X | 第三個模型，按需啟用，每次全新 context | `xverify/` | 只憑 `SPEC` 與 certificate 檔寫極小檢查器 |
| H | repo 擁有者（人） | 全部 | commit、push、裁決、決定什麼可以寫進 README |

- 只寫自己 lane 的目錄，以及 `coord/` 裡屬於自己的列。
- 要交檔案給別的 lane：放在自己目錄下的 `xcheck/`，並在 BOARD 開一項，不要直接寫進對方目錄。
- 獨立性是這個專案的證據來源：lane B 的工作一律用 Gemini 模型，不要在 Antigravity 裡換成 Claude 模型來做；lane X 不得閱讀 lane A、B 的檢查器原始碼。
- 可以讀對方的 certificate 與格式說明；為對方 certificate 寫檢查器時，不讀對方的檢查器原始碼。

## 3. 證據規則

1. heuristic 或 budgeted 搜尋只能產生上界（一棵要被檢查的策略樹）。「找不到 k 手樹」只有在搜尋 exhaustive、且每條 pruning 都有 soundness argument 時，才算下界。
2. 每個宣稱都要有 certificate 檔與檢查器輸出：上界是策略樹（對所有 secret 逐一重播），下界是反證 certificate。
3. 檢查器不採信 certificate 裡的任何數字：capacity、cell 大小、feedback 一律自己重算。
4. 產生者不能替自己升級。E2 以上必須由另一個 lane 的檢查器完成，並在 `VERIFICATION.md` 登記 log 路徑。
5. 文件裡分開標示：已證明的 lemma／計算結果／實驗觀察／猜想。
6. 負面結果也要登記（參數、時間、「未找到」），不得寫成「不存在」。
7. 每條新的 pruning rule 先寫 soundness argument，再用於下界搜尋。

## 4. 證據等級（進度用這個標，不用自述）

| 等級 | 條件 |
|---|---|
| E0 computed | 只有 solver 輸出，沒有 certificate，或 certificate 尚未被任何檢查器驗過 |
| E1 certified | certificate 存在，且通過同一 lane 的檢查器（有 log） |
| E2 cross-verified | 通過另一個 lane 獨立撰寫的檢查器（有 log） |
| E3 reproducible | 再通過 lane X 的檢查器，且 CI 能從乾淨 clone 重跑 |
| E4 formal | Lean kernel 檢查過的定理；註明是否使用 `native_decide` |

一個值 ab(p,c) = k 的等級 = min(上界等級, 下界等級)。README 只寫 E2 以上的值，並標出等級。

## 5. 任務（`coord/BOARD.md`）

- 狀態：`todo` → `claimed` → `running` → `review` → `done`；另有 `blocked`（寫明卡在哪）。
- 開工前先把該列改成 `claimed`，填 lane 與時間。一個 lane 同時最多 claim 2 項（另加背景 job）。
- `review` 表示產出已放好、等另一個 lane 檢查。只有檢查方或 H 可以把它改成 `done`。
- `done` 必須附證據：檔案路徑，以及它讓 `VERIFICATION.md` 的哪一格升到哪一級。
- 寫 BOARD 前重讀一次檔案；只改自己的列，或新增列。不要重排或改寫別人的列。
- claim 超過 24 小時沒有更新，其他 lane 可以在備註欄提出接手，由 H 決定。

## 6. 長時間工作（`coord/JOBS.md`）

凡是預期超過 2 分鐘的計算都算 job，雲端跑的也要登記。

1. 啟動前先讀 JOBS。執行緒預算：全機同時最多 10 條（H 可調整）；8 條以上的重 job 同時只能有一個；檢查器等 2 條以內的輕 job 可以並行。記憶體不足時不要啟動。
2. 先登記再啟動：job id、lane、對應任務、完整指令、執行緒、timeout、run 目錄。啟動後補 PID 與開始時間。
3. job id 與 run 目錄：`<lane 目錄>/runs/<YYYYMMDD-HHMM>-<lane>-<slug>/`，內含 `cmd.txt`、`stdout.log`、`meta.json`（原始碼 commit、是否有未 commit 修改、執行檔 SHA-256）。
4. 輸出只寫進自己的 run 目錄。不得直接寫 `results/` 或 `out/`，也不得覆寫任何既有檔案。
5. 啟動前把執行檔複製進 run 目錄再執行，之後重新編譯才不會影響正在跑的 job。
6. 一定要設 timeout。log 至少每 10 分鐘有一行進度。
7. 等 job 的時候不要佔住工作階段：登記後去做別的任務，之後回來讀 log 尾端。
8. 結束時更新該筆：結束時間、exit code、一句結論、輸出檔與 SHA-256。產出 certificate 的話，在 BOARD 開一項交叉驗證。
9. 只有 job 的 lane 或 H 可以終止 job。log 超過 30 分鐘沒有新內容時，其他 lane 只能在備註標 `stale?`。
10. 通過檢查後才「升格」：把 certificate 複製到 `results/`（lane B）或 `out/`（lane A），檔名帶足以區分的參數。

## 7. Git 與 repo 內容

- agent 不執行 `git commit`、`push`、`rebase`、`reset`、`stash`、`checkout`、`clean`。commit 與 push 由 H 做，或由 H 在當次對話明確要求後代為操作。
- commit 一律用 H 的帳號，訊息不加任何 AI 署名（`Co-Authored-By`、`Generated with` 等）。
- 一個 commit 只含一個 lane 的檔案；不要 commit 正在被 job 寫入的檔案。
- 改寫歷史、切換分支等操作，只在 JOBS 沒有 `running`、且各 lane 沒有未 commit 的修改時進行。
- repo 只放與實驗、證明有關的內容：原始碼、certificate、log、run 紀錄、報告、格式說明。
- 報告與 README 用中性敘述：不用第二人稱，不寫對話過程、工作階段、工具環境的狀況。
- 不 commit 執行檔與快取（見 `.gitignore`）。

### 分支與 PR 規範（Branch Policy）

- **`main` 為受保護主幹**：功能與證明開發一律在獨立分支進行，不直接 push 到 `main`，統一經由 PR 合併。
- **分支命名**：各 lane 使用 `lane-a/<slug>`、`lane-b/<slug>`、`lane-x/<slug>`；跨 lane 協調或基礎設施使用 `coord/<slug>` 或 `feature/<slug>`。
- **獨立審查與合併門檻**：PR 合併前必須通過獨立審核者（全新 context 的 review agent、另一 lane 或 H）審查並附檢查證據（build／測試／檢查器通過）。
- **合併策略**：使用 `--merge`（merge commit）以保留單一 commit 對應單一 lane 的邊界；合併後刪除來源工作分支。
- **衝突隔離**：每個 PR 只解自身與 `main` 的衝突；其他並行分支的衝突留待該分支同步 `main` 時另行處理。

## 8. 工作階段結束前

1. 更新自己在 BOARD 的列（狀態、下一步）。
2. 更新自己在 JOBS 的每一筆。
3. 有新證據就更新 `VERIFICATION.md`（只有 lane A 與 H 改這個檔；其他 lane 在 BOARD 的 `review` 列附上 log 路徑）。
4. 未完成的工作留一句「下一步從哪裡接」。
