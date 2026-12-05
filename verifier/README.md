# Generalized AB verifier

此目錄可獨立於主搜尋器建置。C++ 程式只讀憑證資料，從頭枚舉合法碼、計算 feedback、重建相容集合。Lean 規格以任意 `p, c : Nat` 為參數，合法遊戲的條件為 `p ≤ c`。

## 執行

從工作區根目錄執行下列命令。範例使用支援 C++17 的 GCC，`-fopenmp` 用於平行處理彼此獨立的檢查，判定與輸出順序固定。可加上 `-march=native` 以使用本機的 popcount 指令。

```sh
g++ -std=c++17 -O3 -fopenmp verifier/verify.cpp -o abverify
./abverify count 9
./abverify upper 9 ab59/out/strategy7_tree.txt 7
./abverify lower 9 ab59/out/refutation_0A3B_k5.cert 0A3B
```

| `c` | `P(c,5)` |
|---:|---:|
| 5 | 120 |
| 6 | 720 |
| 7 | 2,520 |
| 8 | 6,720 |
| 9 | 15,120 |
| 10 | 30,240 |

`upper C TREE DEPTH` 接受 `id depth guess nchild reply:child ...` 的策略樹，第一列是 root。深度欄只作格式檢查，步數以實際重放為準。每個節點和邊都必須由至少一個合法 secret 重放到，所有合法 secret 都必須在預算內遇到與自己完全相同的 guess。猜中的那次計入步數。憑證以 1 起算符號，可寫成 `12345` 或 `1,2,3,4,5`，符號 10 使用逗號格式。

`refute C TABLE DEPTH` 接受任意預算的明示下界憑證。每列為 `node guess reply child`，root ID 為 0。每個剩餘步數大於零的可達狀態都要為每個合法 guess 提供一列及一個非終止回應。預算用盡時，程式必須仍能重建至少一個相容 secret，該葉無需附列。節點 ID 可以重用，每條到達路徑依自己的候選集合與剩餘步數重驗。這個格式的大小視展開樹而定。

`lower C REFUTATION FIRST_REPLY [REMAINING]` 讀取現有 G2/G3 壓縮格式，支援剩餘手數 `REMAINING` 為 `4`（檢查五步預算）或 `5`（預設，檢查六步預算）。命令列提供第一手 `12345` 的回應。每個 G2 區塊提供第二手及一個非終止回應，每列 G3 提供第三手及一個非終止回應。標記 `S` 以重算容量否決（`REMAINING=5` 比 `m3`，`REMAINING=4` 比 `m2`）。標記 `N` 檢查該猜測未分割當前集合。標記 `D` 在 `REMAINING=5` 時檢查每一個第四手（並在需要時檢查每一個第五手），在 `REMAINING=4` 時檢查不存在兩步分離猜測。未列出的第二手軌道逐一檢查是否未分割第一手集合，或有非終止分支超過容量（`REMAINING=5` 比全域四步容量，`REMAINING=4` 比該回應之 `m3`）。程式忽略記錄中的 stabilizer 大小、代表數及 bucket 大小。單字元格式同時支援 `1`–`9` 與 `A`=10。

## AB(5,9) 驗證結果

- 上界重放涵蓋 15,120 個合法 secret 和 15,820 個節點。最壞第七手猜中，有 1,103 個 secret 用滿七手。
- 下界驗證以第一回應 `0A3B` 得到 3,840 個相容 secret。35 個第二手軌道全數覆蓋，其中 5 個由四步容量排除。共檢查 70,375 筆容量見證和 24,936 筆終局見證。
- 兩項 C++ 檢查推出 `AB(5,9) = 7`。

## 壓縮下界的 soundness

令 `C(g,r)` 為回應 `r` 的所有合法 secret。對固定候選集合 `T`，令 `capₖ(T)` 為某個至多用 `k` 步的策略能實際猜中的 `T` 中最大 secret 數。以下檢查允許所有合法 guess，包含與過去回應不相容的 guess。

1. **分支。** 若以 `g` 起手，猜中至多涵蓋一個 secret。每個非終止分支的候選為 `T ∩ C(g,r)`。子策略可使用該分支的整段歷史，但它在分支內只有共同的既往歷史，因此剩餘覆蓋數受子集合的容量限制。若每個合法首猜都有一個無法在剩餘步數內解完的非終止分支，原狀態也無法解完。
2. **兩步容量。** 固定第一手 `g`，每個回應最多涵蓋一個可在兩步內猜中的 secret。對每個非空非終止回應任選一個代表並在第二手猜它，即可達到這個數。故 `cap₂(T)` 等於各合法 `g` 所產生不同回應數的最大值。兩步能解完 `T` 當且僅當有一個合法 guess 在 `T` 上的 feedback 互異。
3. **更深容量。** 對所有可能的首猜取最大值。固定首猜的覆蓋數為猜中項加所有非終止子分支的容量總和。由於每個分支可獨立選擇策略，這給出等式。若只需要上界，各子分支亦可使用上界。程式以此重算 `cap₃(C(12345,r))` 和 `cap₄(X)`，其中 `X` 為全體合法碼。由集合包含關係，位於任何 `C(g,r)` 的候選集合，其容量至多為 `capₖ(C(12345,r))`。
4. **對稱。** 令 `τ(x)[i] = σ(x[ρ(i)])`，其中 `σ` 和 `ρ` 分別為所有符號及所有位置上的雙射。對 guess 與 secret 同時施加同一組置換。共有符號透過 `σ` 雙射對應，exact 位置集合透過 `ρ` 雙射對應，所以 feedback 和是否猜中均保持。把策略的輸入歷史逐筆反向搬移、輸出的 guess 正向搬移，即保持剩餘預算和成功性。符號置換可把任一首猜送到 `12345`，因此可檢查固定首猜的分支。
5. **軌道覆蓋。** 程式只使用固定全部歷史 guess 的置換，因此保持該歷史的候選集合。任一代表已核對的失敗回應會轉移到它的置換像。實作直接標記每個合法 guess 的位置，核對覆蓋完整性。代表的 canonical 排序、憑證宣告的軌道數和 hash 均不參與判定。若未來提供跨狀態的 canonical ID，重用證明須附可檢查的雙射，並驗證兩個重算狀態確實互為像，且剩餘預算相符。

最後一手錯猜，即使回應把候選縮成一個 secret，仍然失敗。基底 refutation 是剩餘零步且候選非空。

## Lean 和信任邊界

從 `verifier` 目錄執行 `lake build`。`ABGame.Spec` 定義合法碼、feedback、歷史、策略、最小預算和上下界量詞。 `ABGame.Checker` 證明策略機重放、明示下界 checker 及任意已證明 feedback 保持的雙射之 soundness。 `ABGame.TreeFile` 將策略檔接到重放 checker，透過 `mem_allCodes` 證明規格中的每個合法 secret 都被涵蓋。

`lake build` 編譯整個 `ABGame` 套件（含 `Spec`、`Checker`、`TreeFile`、`Symmetry`、`FastOps`、`Capacity`、`AB55`、`AB56`、`AB57`）。`lake build ABGame.Tests` 執行 kernel 降階與 `checkK5Refutation` 測試。`lake build ABGame.Benchmark` 對 `AB(5,9)` 策略檔執行 Lean 檢查並印出 `ab59_le` 的公理依賴。

- **一般化 soundness 定理。** 由 Lean kernel 檢查證明項（含 `fileUpperCheckFast_sound`、`checkK4Refutation_sound`、`checkK5Refutation_sound` 等任意 `p ≤ c` 之容量與軌道覆蓋定理），公理依賴僅為 `[propext, Classical.choice, Quot.sound]`，無 `native_decide`。
- **已形式化實例（`AB 5 5 = 6`、`AB 5 6 = 6`、`AB 5 7 = 6` 與 `AB 5 9 ≤ 7`）。** 各模組（`ABGame.AB55`、`ABGame.AB56`、`ABGame.AB57`、`ABGame.Benchmark`）以 `native_decide` 驗證具體憑證。Lean kernel 檢查由 soundness 定理推得上下界的證明項，接受 native 計算結果時另依賴 Lean 編譯器、native evaluator 和執行環境，並於 `#print axioms` 明確列出。
- **大型壓縮下界（如 `AB(5,10)`、`AB(5,9)`）。** 由 C++ verifier 依上述論證檢查。接受該計算的 TCB 含 checker 實作、C++ 編譯器、標準函式庫、OpenMP runtime 和執行環境。`checkK5Refutation_sound` 已在 Lean 完成一般化證明，但 `AB(5,10)` 實例於單執行緒 `native_decide` 下耗時較長，尚未納入預設 `lake build`。
- **憑證產生器。** 主搜尋器產出可否證的資料。兩套 checker 的模型或規則若有錯，成果仍受影響。任何 checker 都不採用搜尋器的 feedback 表、候選集合或 hash 作為數學事實。

[Lean 的證明驗證與 native 計算說明](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)
