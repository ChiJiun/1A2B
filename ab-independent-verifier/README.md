# Independent Verifier & Lean 4 Formalization for Generalized `AB(p, c)` Without Repetition

本目錄（`ab-independent-verifier/`）為**完全獨立於主搜尋器**的可執行憑證驗證器（Executable Certificate Verifier）與 Lean 4 形式化證明框架（`ABVerify`），用於驗證無重複符號之一般化 Bulls-and-Cows 遊戲 $AB(p, c)$ 的最佳最壞情況步數（Optimal Worst-Case Guesses）。

核心保證：
> **「搜尋器可以有任意搜尋、啟發式、剪枝或對稱化 bug；但只要其輸出的有限憑證（finite certificate）通過本獨立驗證器與 Lean 4 形式化檢驗器，最終定理 `AB p c = k` 依然在數學上嚴格成立。」**

---

## 1. 數學規格與研究範圍

對整數參數 $0 \le p \le c$：
- **符號集**：`Symbol c := Fin c`（共 $c$ 個相異符號 $\{0, \dots, c-1\}$）。
- **合法編碼（Secret 與 Legal Guess 共用型別）**：`Code p c`，長度為 $p$ 且**兩兩互異（Pairwise Distinct）**的符號序列。
- **合法編碼總數**：
  $$|\text{Code}(p, c)| = P(c, p) = \frac{c!}{(c - p)!}$$
  第一階段與第二階段目標參數（$p = 5$）：
  | 實例 | $p$ | $c$ | 合法 Secret / Guess 數 $P(c, p)$ | 非勝利合法 Feedback 數 $M(p, c)$ |
  |---|---:|---:|---:|---:|
  | $AB(5, 5)$ | 5 | 5 | $120$ | $4$ |
  | $AB(5, 6)$ | 5 | 6 | $720$ | $9$ |
  | $AB(5, 7)$ | 5 | 7 | $2,520$ | $13$ |
  | $AB(5, 8)$ | 5 | 8 | $6,720$ | $16$ |
  | $AB(5, 9)$ *(Benchmark 1)* | 5 | 9 | $15,120$ | $18$ |
  | $AB(5, 10)$ | 5 | 10 | $30,240$ | $19$ |
- **回饋函數**：`feedback(g, s) = (A, B)`
  - $A = |\{ i \in \{0,\dots,p-1\} \mid g_i = s_i \}|$（位置與符號皆同）
  - $B = \text{common}(g, s) - A$（共同符號數扣除 $A$；已在 `Spec.lean` 形式化證明等價於位置不同但出現於 $s$ 的符號數 `misplacedAux`，且 $A \le \text{common}$ 無截斷減法下溢）
- **自適應策略與勝利條件**：
  - `History p c := List (Code p c × Score)`
  - `Strategy p c := History p c → Code p c`（允許使用完整歷史，且**允許猜測不在當前候選集內的 out-of-candidate probe guess**，但型別強制必須為無重複合法 `Code p c`）
  - `solvesWithin strategy secret k`：從空歷史出發，必須在**至多 $k$ 次實際猜測內猜中 `g = secret`**（最後一次猜中本身計入第 $k$ 步；$k = 0$ 恆為 `False`；僅將候選集縮小至 $|C| = 1$ 但尚未實際猜出 `secret` **不算完成**）。
- **最佳最壞情況步數 `AB p c`**：
  使 `∃ strategy, ∀ secret, solvesWithin strategy secret k` 成立之最小自然數 $k$。由 `Spec.lean` 中的 `ab_eq_of_bounds` 拆解為：
  - **Upper bound**：`∃ strategy : Strategy p c, ∀ secret : Code p c, solvesWithin strategy secret k`
  - **Lower bound**：`∀ strategy : Strategy p c, ∃ secret : Code p c, ¬ solvesWithin strategy secret (k - 1)`

---

## 2. 專案結構

```text
ab-independent-verifier/
├── verify_ab.py                 # 零外部依賴之獨立 Python 憑證驗證器（~380 行，純標準庫）
├── cert_to_lean.py              # 驗證通過後自動轉譯 JSON 憑證為 Lean 4 定理模組
├── test_verifier.py             # 單元測試 + 9 大規格漏洞對抗測試 + AB(5,9) 實例測試
├── README.md                    # 架構說明、憑證規格、對稱性定理與 TCB 審計文件
└── lean/                        # 純 Lean 4 Core (`Init`，零 Mathlib 依賴) 形式化專案
    ├── lean-toolchain           # leanprover/lean4:v4.35.0
    ├── lakefile.toml
    ├── ABVerify.lean
    └── ABVerify/
        ├── Spec.lean            # [TCB 核心] AB(p,c) 定義、基礎回饋性質與 ab_eq_of_bounds
        ├── Enumeration.lean     # allCodes 窮舉、完備性、互異性與 P(c,p) = c!/(c-p)! 證明
        ├── Symmetry.lean        # S_p × S_c 對稱群、回饋不變性與 OR-節點穩定子健全性定理
        ├── UpperChecker.lean    # 上界策略樹/DAG 獨立重播檢驗器與 checkUpper_sound
        ├── LowerChecker.lean    # 下界不可行性 DAG 檢驗器、容量界與 checkLower_sound
        ├── Certificate.lean     # 雙邊憑證橋接定理 verify_ab_exact / checkExactAB_sound
        ├── SmallGames.lean      # 純 kernel (`rfl`) 端到端小規模定理：AB(1,1)=1, AB(2,2)=2, AB(2,3)=3, AB(5,5)>4
        └── Benchmark59.lean     # AB(5,9) 與 AB(5,5)..AB(5,10) 接入介面
```

---

## 3. 憑證架構與 JSON 交換格式（供主搜尋器對接）

整體流程將龐大的搜尋演算法完全排除於 TCB 之外：

```text
Untrusted Main Searcher
   │  (輸出 JSON Certificate Bundle)
   ▼
verify_ab.py  ──────► 獨立重算 P(c,p)、feedback、候選過濾、全 secret 重播、對稱雙射與穩定子條件
   │  (通過後由 cert_to_lean.py 轉為 RawUpperCert / RawLowerCert)
   ▼
Lean 4 (ABVerify) ──► checkUpper_sound + checkLower_sound + ab_eq_of_bounds
   │
   ▼
theorem ab_exact : AB 5 9 = k
```

### 3.1 頂層 Bundle 格式
```json
{
  "p": 5,
  "c": 9,
  "k": 6,
  "upper": { ... },
  "lower": { ... }
}
```
（亦支援單獨只含 `"upper"` 或只含 `"lower"` 進行單邊驗證；編碼可寫 `[0, 1, 2, 3, 4]` 或字串 `"01234"`；分數可寫 `[1, 2]` 或 `"1A2B"`。）

### 3.2 Upper-Bound 憑證（支援 Flat DAG 與 Nested Tree 兩種寫法）
- **寫法 A（節點陣列 / DAG，推薦大型策略樹）**：
  ```json
  "upper": {
    "root": 0,
    "nodes": [
      { "guess": [0, 1, 2, 3, 4], "edges": [[[0, 3], 1], [[1, 2], 2]] },
      { "guess": [0, 5, 6, 7, 8], "edges": [] }
    ]
  }
  ```
- **寫法 B（巢狀決策樹）**：
  ```json
  "upper": {
    "tree": {
      "guess": "01234",
      "children": {
        "0A3B": { "guess": "05678", "children": { ... } },
        "4A0B": "01235"
      }
    }
  }
  ```
- **獨立檢驗規則**：忽略憑證中任何 `candidates`、`bucket_size`、`depth`、`hash` 欄位；逐一重播全部 $P(c, p)$ 個合法 secret，每步重算 `feedback(g, s)`，並強制在 $\le k$ 步內出現 `g == s`。

### 3.3 Lower-Bound 憑證（拓撲序不可行性 DAG）
證明不存在策略可在 $d = k - 1$ 步內解出所有合法 secret。`nodes` 按嚴格拓撲序排列（任何 `ref_idx` 必須嚴格小於當前節點索引 `idx`，結構上杜絕循環論證）：
```json
"lower": {
  "d": 5,
  "root_idx": 1,
  "nodes": [
    {
      "depth": 4,
      "candidates": [[1, 2, 3, 5, 6], ...],
      "rule": { "type": "all_guesses_cap_bound" }
    },
    {
      "depth": 5,
      "use_all_codes": true,
      "rule": {
        "type": "branch_guesses",
        "reps": [
          {
            "guess": [0, 1, 2, 3, 4],
            "score": [0, 3],
            "reason": {
              "type": "child_ref",
              "score": [0, 3],
              "ref_idx": 0,
              "pi": [0, 1, 2, 3, 4],
              "tau": [0, 1, 2, 3, 4, 5, 6, 7, 8]
            }
          }
        ],
        "entries": [
          {
            "type": "orbit_sym",
            "guess": [0, 1, 2, 3, 5],
            "rep_idx": 0,
            "pi": [0, 1, 2, 3, 4],
            "tau": [0, 1, 2, 3, 5, 4, 6, 7, 8]
          }
        ]
      }
    }
  ]
}
```
每個節點 `(C, depth)` 支援 5 種經 Lean 4 證明健全（sound）的不可行理由：
1. `"empty_depth"`：`depth == 0` 且 $|C| \ge 1$（且驗證 $C$ 無重複元素）。
2. `"cap_bound"`：$|C| > \text{maxCap}(p, c, \text{depth})$，其中 $\text{maxCap}(p, c, 0) = 0$，$\text{maxCap}(p, c, d+1) = 1 + M(p, c)\cdot\text{maxCap}(p, c, d)$，已在 `LowerChecker.lean` 形式化證明：
   - $A < p$（當 $s \neq g$）
   - $A + B \le p$
   - $(A, B) \neq (p - 1, 1)$（`no_one_mismatch_perm`）
   - $A + B \ge 2p - c$（排容原理 `inclusion_exclusion_lists`）
3. `"subsumed"`：引用先前已驗證節點 `ref_idx < idx`，滿足 `depth <= ref.depth`，並給出顯式雙射 $(\pi \in S_p, \tau \in S_c)$ 使 $\gamma_{(\pi, \tau)}(C_{\text{ref}}) \subseteq C$（`unsolvable_of_sym_subsumption`）。
4. `"all_guesses_cap_bound"`：`depth = m + 1`，驗證器窮舉全部 $P(c, p)$ 個合法猜測 $g \in \text{Code}(p, c)$，確認每個 $g$ 皆存在某個回饋桶超過 $\text{maxCap}(p, c, m)$。
5. `"branch_guesses"`：`depth = m + 1`，涵蓋全部 $P(c, p)$ 個合法猜測：
   - 直接理由：`cap_leaf`、`collision_pair`（當 $m=1$ 時僅需 $O(1)$ 檢查 $C$ 中兩個相異候選碼對 $g$ 產生相同非勝利回饋）、或 `child_ref`（桶子集經 $(\pi, \tau)$ 包含已驗證節點 `ref_idx < idx`）。
   - 對稱軌道理由 `orbit_sym`：見下節對稱性健全性條件。

---

## 4. 對稱化約與 Position Permutation 使用條件分析

令群 $G = S_p \times S_c$ 作用於 `Code p c`：
$$\gamma_{(\pi, \tau)}(x)_i := \tau\big(x_{\pi(i)}\big).$$
我們在 `Symmetry.lean` 中形式化證明了 `feedback_applySym`：對任意雙射 $\pi \in S_p$、$\tau \in S_c$ 及任意 $g, s \in \text{Code}(p, c)$，當 $(\pi, \tau)$ **同時一致作用於 $g$ 與 $s$** 時：
$$\text{feedback}(\gamma(g), \gamma(s)) = \text{feedback}(g, s).$$

然而在搜尋與憑證中，$G = S_p \times S_c$ 有**兩種截然不同的使用場景**，其健全性條件不同（這正是搜尋器最容易出 bug 之處）：

1. **狀態間同構／子集歸約（跨節點 Canonicalization / Transposition Lookup）**：
   - 欲由「$(C_{\text{ref}}, d_{\text{ref}})$ 不可解」推論「$(C, d)$ 不可解」（$d \le d_{\text{ref}}$）：
   - **充要條件**：存在**同一組**雙射 $(\pi, \tau) \in S_p \times S_c$ 統一作用於 $C_{\text{ref}}$ 中所有元素，使得 $\gamma_{(\pi,\tau)}(C_{\text{ref}}) \subseteq C$（見 `unsolvable_of_sym_subsumption`）。不需保持歷史固定，但**嚴禁**對 $C_{\text{ref}}$ 中不同候選碼套用不同位置排列。
2. **同一 OR-節點內的猜測對稱剪枝（Guess-Orbit Pruning at Fixed Candidate Set $C$）**：
   - 在固定候選集 $C$ 上，欲由「代表猜測 $g_1$ 的回饋桶 $B_1 = C_{g_1, sc}$ 不可解」推論「另一猜測 $g_2 = \gamma(g_1)$ 也不可解」：
   - **嚴格健全性條件（`bucket_unsolvable_of_guess_sym`）**：除了 $\gamma(g_1) = g_2$ 外，**$\gamma$ 必須將 $B_1$ 映入 $C$ 內**（特別地，當 $\gamma(C) = C$，即 $\gamma \in \text{Aut}(C)$ 為 $C$ 的集合穩定子時必成立）！
   - **典型陷阱**：在進行過第 1 步猜測（例如 `01234` 得到 `0A3B`）後，$C$ 的位置對稱性已與符號 $\{0..4\}$ 耦合：若單獨對位置做排列 $\pi \in S_5$ 而不對符號 $\{0..4\}$ 同步施加逆排列 $\pi^{-1}$，則 $\gamma(C) \neq C$！`test_verifier.py` 中的 `test_symmetry_invariance_and_position_permutation_condition` 構造了具體反例：未穩定 $C$ 的 $(\pi, \tau)$ 將不可行猜測映到了**實際可解出 $C$** 的猜測，並驗證 `verify_ab.py` 與 `LowerChecker.lean` 會精準攔截此錯誤。

---

## 5. 九項規格漏洞（Specification Bugs）逐項防護對照表

| # | 潛在規格漏洞 | `verify_ab.py` 防護與對抗測試 | Lean 4 (`ABVerify`) 型別／定理防護 |
|---|---|---|---|
| 1 | Secret 允許重複符號 | `parse_code` 雙層迴圈檢查兩兩互異；`test_reject_duplicate_symbols_in_guess_and_candidates` | `Code p c` 結構體攜帶 `distinct : PairwiseDistinct syms` |
| 2 | Guess 允許重複符號（非法 probe） | 上下界所有猜測皆經 `parse_code` 驗證無重複 | `Strategy p c := History p c → Code p c`，回傳型別強制無重複 |
| 3 | Feedback `B` 未扣除 `A` | `b = common - a` 並於測試與錯位定義交叉比對 | `Spec.lean` 定理 `feedback_cows_eq_misplaced` 證明 `B = misplacedAux` |
| 4 | 最後猜中那一步未計入步數 | 根節點 `step = 1`，`g == s` 當步計入 `step <= k` | `solvesWithin σ s 0` 為 `False`；`solvesWithin_one_iff : solvesWithin σ s 1 ↔ σ [] = s` |
| 5 | 唯一確定 secret（$|C|=1$）誤算完成 | `step == k` 且 `g != s` 直接拋出 `VerificationError`；`AB(2,2)=2` 測試 | `solvesFrom` 僅在 `g = s` 時終止；`SmallGames.ab_2_2 : AB 2 2 = 2` |
| 6 | Strategy 量詞漏掉非候選 probe guess | 下界 `branch_guesses` 與 `all_guesses_cap_bound` 強制覆蓋全部 $P(c, p)$ 個 `all_codes`；含反例測試 | `Strategy p c` 不限制回傳值屬於候選集；`LowerChecker` 對 `allCodes p c` 全稱檢查並由 `mem_allCodes` 轉為 `∀ g : Code p c` |
| 7 | 下界定理量詞方向或重複候選膨脹 $|C|$ | 強制檢查 `len(set(cands)) == len(cands)` 與 `ref_idx < cur_idx` | 目標型別直接為 `∀ strategy, ∃ secret, ¬ solvesWithin strategy secret (k-1)`；節點強制驗證 `checkDistinct C = true` |
| 8 | Symbol relabeling 未驗雙射或破壞回饋 | `parse_perm` 驗證 $\{0..c-1\}$ 雙射；隨機與窮舉測試 | `parsePerm` 檢查雙邊逆函數，`feedback_relabel` 形式化證明回饋不變 |
| 9 | Position permutation 使用條件錯誤 | `orbit_sym` 強制檢查 `apply_sym(pi, tau, s) in cand_set`；含具體反例測試 | `bucket_unsolvable_of_guess_sym` 顯式要求 `∀ s ∈ filterBucket, applySym γ s ∈ C` |

---

## 6. Trusted Computing Base (TCB) 明確清單

### 6.1 核心 Kernel-Checked 模式（`cert_to_lean.py --mode kernel`，如 `SmallGames.lean`）
在此模式下，證明使用 `rfl` 由 Lean 4 Kernel 直接規約：
- **屬於 TCB 的組件（需人工審閱）**：
  1. Lean 4 Kernel（`leanprover/lean4:v4.35.0`）及標準古典邏輯公理（`propext`, `Classical.choice`, `Quot.sound`）。
  2. `ABVerify/Spec.lean`（約 220 行）：`Symbol`、`PairwiseDistinct`、`Code`、`feedback`、`History`、`Strategy`、`solvesWithin`、`AB` 的數學定義。
- **不在 TCB 內的組件（有 bug 也不會產生偽定理）**：
  - 主搜尋器（Searcher / Solver）的全部程式碼與剪枝啟發式
  - `verify_ab.py` 與 `cert_to_lean.py`
  - `Enumeration.lean`、`Symmetry.lean`、`UpperChecker.lean`、`LowerChecker.lean`、`Certificate.lean`（因所有健全性定理皆由 Lean Kernel 完整檢查，無任何 `sorry` 或自訂 `axiom`）

### 6.2 Native Evaluation 模式（`cert_to_lean.py --mode native`，適用於大型憑證之 `by native_decide`）
當 $AB(5, 9)$ 或 $AB(5, 10)$ 的憑證規模較大、使用 `by native_decide` 加速布林檢驗函數 `checkUpper` / `checkLower` 求值時：
- **額外加入 TCB 的信任假設**：
  3. `Lean.ofReduceBool` / `native_decide` 機制：信任 Lean 4 編譯器（コード生成、C 編譯器與執行期記憶體安全）對純函數 `checkUpper` 與 `checkLower` 的原生求值結果與語意規約一致。
- **緩解措施（Defense in Depth）**：
  - 每一份憑證皆先通過**完全獨立實作的純 Python 驗證器 `verify_ab.py`** 逐 secret／逐節點驗證，再交由 Lean 4 `checkUpper` / `checkLower` 雙重獨立檢驗；兩個不同語言、不同實作的檢驗器同時在純布林計算上產生一致假陽性的機率趨近於零。

---

## 7. 使用方式

```bash
# 1. 執行獨立驗證器自我測試與 9 大規格漏洞對抗測試
python ab-independent-verifier/test_verifier.py

# 2. 獨立驗證主搜尋器產出之 AB(5,9) 憑證
python ab-independent-verifier/verify_ab.py path/to/ab_5_9_cert.json

# 3. 轉譯為 Lean 4 定理模組 ABVerify/Generated/AB_5_9.lean
python ab-independent-verifier/cert_to_lean.py path/to/ab_5_9_cert.json \
  -o ab-independent-verifier/lean/ABVerify/Generated/AB_5_9.lean --mode native

# 4. 在安裝有 elan / Lean 4 (v4.35.0) 的環境（如 WSL）編譯驗證全部定理
cd ab-independent-verifier/lean && lake build
```
