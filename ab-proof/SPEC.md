# SPEC：定義與 `ab-proof` 的 certificate 格式

本檔只描述「宣稱是什麼、檔案長什麼樣、檢查器必須確認什麼」，不含任何實作細節。任何獨立檢查器（包含 lane A、lane X 或形式化驗證器）應只憑本檔與 certificate 檔，就能從零重算規則並驗證宣稱。

---

## 1. 定義

- **參數**：整數 $p, c$，滿足 $1 \le p \le c$。
- **Symbol 集合**：$\Sigma_c = \{0, 1, \dots, c - 1\}$（以 0 起算）。
- **合法 code**：長度為 $p$、各位置 symbol 兩兩相異的序列 $x = (x_0, \dots, x_{p-1}) \in \Sigma_c^p$。所有合法 code 的集合記作 $X$，大小為 $N = P(c, p) = \frac{c!}{(c - p)!}$。
- **檔案中的 code 表示法**：以半形逗號分隔的 0 起算十進位整數，例如 `0,1,2,3,4` 或 `1,0,5,6,9`。此表示法對任意 $c$ 皆無歧義。
- **Feedback**：對任意 $g, s \in X$，定義 $f(g, s) = (A, B)$：
  - $A = |\{j \in \{0, \dots, p-1\} : g_j = s_j\}|$（位置與 symbol 皆相符個數）；
  - $B = |\{g_0, \dots, g_{p-1}\} \cap \{s_0, \dots, s_{p-1}\}| - A$（共有 symbol 數減 $A$）。
  - 檔案中寫作 `<A>A<B>B`，例如 `0A3B`。`pA0B` 稱為 **win**（終止回應），且 $f(g, s) = (p, 0) \iff g = s$。
- **可達回應集合**：
  $$R(p, c) = \{(A, B) \in \mathbb{Z}_{\ge 0}^2 : \max(0, 2p - c) \le A + B \le p,\ (A, B) \neq (p - 1, 1)\}.$$
  非終止可達回應集合記作 $R_{\mathrm{nt}}(p, c) = R(p, c) \setminus \{(p, 0)\}$。
- **遊戲與可解性**：秘密 $s \in X$。每一手允許猜測任意合法 code $g \in X$（不限於與過去回應相容者），並得到回應 $f(g, s)$。必須實際猜中 $s$ 本身才結束，猜中的那一手計入總手數。
  對任意候選集合 $S \subseteq X$，定義 $\mathrm{Solv}_k(S)$：
  - $\mathrm{Solv}_0(S) \iff S = \varnothing$。
  - 對 $k \ge 1$，$\mathrm{Solv}_k(S) \iff S = \varnothing$，或存在 $g \in X$，使得對每個 $r \in R_{\mathrm{nt}}(p, c)$，分支集合
    $$S \cap C(g, r) = \{s \in S : f(g, s) = r\}$$
    皆滿足 $\mathrm{Solv}_{k-1}$。
  - $\mathrm{ab}(p, c) = \min \{k \ge 1 : \mathrm{Solv}_k(X)\}$。
- **對稱群作用**：對稱群 $G = S_c \times S_p$ 的元素 $\tau = (\sigma, \rho)$（$\sigma$ 為 $\Sigma_c$ 上的雙射，$\rho$ 為 $\{0, \dots, p-1\}$ 上的雙射）以左作用定義於 $X$ 上：
  $$(\tau(x))_{\rho(j)} = \sigma(x_j) \qquad \forall j \in \{0, \dots, p-1\}.$$
  對所有 $g, s \in X$，皆有 $f(\tau(g), \tau(s)) = f(g, s)$ 與 $\tau(g) = \tau(s) \iff g = s$，因此 $\mathrm{Solv}_k(\tau(S)) \iff \mathrm{Solv}_k(S)$。

---

## 2. 上界 certificate：策略樹（`AB_STRATEGY_CERT v1`）

**宣稱**：$\mathrm{ab}(p, c) \le D$。檔案例：`results/ab_5_9/ab_5_9_upper_d7.strategy.cert`。

### 2.1 檔案格式

純文字逐行格式（無註解行）：

```text
AB_STRATEGY_CERT v1
P <p>
C <c>
DEPTH <D>
NODES <M>
<id> <guess_csv> <nchild> <r_1>:<child_1> <r_2>:<child_2> ...
...
END
```

- 前 5 行為固定標頭，最後 1 行為固定結尾 `END`（支援 LF 或 CRLF 換行；欄位以 ASCII 空白分隔，整數為十進位非負整數，標頭與 `END` 之間不可有空行或註解行）。
- 參數須滿足 $1 \le p \le c$、$D \ge 1$。
- 中間恰有 $M \ge 1$ 筆節點列，`<id>` 必須嚴格依序為 `0, 1, ..., M - 1`。節點 `0` 為根節點。
- `<guess_csv>` 為 0 起算逗號分隔之合法 code。
- `<nchild>` 為非負整數，且必須等於該列後方 `<r>:<child>` 欄位的個數。葉節點（只需直接猜出唯一剩餘秘密時）`<nchild> = 0`。
- 每個 `<r>` 必須屬於 $R_{\mathrm{nt}}(p, c)$（不可為 win），且同一節點內不可重複；`<child>` 必須為 `0..M-1` 之合法節點 ID。

### 2.2 檢查器必須確認的事

1. 標頭、結尾、節點 ID 連續性、所有 `<guess_csv>` 合法性、邊標籤皆為相異非終止可達回應且目標節點 ID 合法。
2. 檢查器從零枚舉 $X$ 中的每一個合法秘密 $s$，由根節點 `0` 出發重放：
   - 令 `steps = 0`、`cur = 0`。
   - 重複：
     1. `steps ← steps + 1`，確認 `steps ≤ D`。
     2. 以規則重算 `r = f(node[cur].guess, s)`。
     3. 若 `r = (p, 0)`，確認 `node[cur].guess = s`，此秘密通過並停止。
     4. 否則節點 `cur` 必須存在標籤為 `r` 的出邊 `r:next`，令 `cur ← next` 繼續。
3. 所有 $N = P(c, p)$ 個合法秘密皆須於不超過 $D$ 手內以實際猜中終止。

---

## 3. 下界 certificate：反證 DAG（`AB_REFUTE_CERT v1`）

**宣稱**：$\neg \mathrm{Solv}_D(X)$，即 $\mathrm{ab}(p, c) \ge D + 1$。檔案例：`results/ab_5_5/ab_5_5_lower_d5.refute.cert`、`results/ab_5_9/ab_5_9_lower_d6.refute.cert`。

### 3.1 檔案格式

純文字逐行格式（無註解行）：

```text
AB_REFUTE_CERT v1
P <p>
C <c>
DEPTH <D>
ROOT <root_id>
NODES <M>
<id> <rem_depth> <RULE> [args...]
...
END
```

- 檔案格式採用 ASCII 空白分隔欄位、十進位非負整數、LF 或 CRLF 換行；標頭與 `END` 之間不可有空行或註解行。參數須滿足 $1 \le p \le c$、$D \ge 0$。
- 節點列恰有 $M \ge 1$ 筆，`<id>` 嚴格依序為 `0, 1, ..., M - 1`，且 `0 ≤ root_id < M`。
- **嚴格無環（拓撲序）**：任何 `BRANCH` 的 `<child_id>` 與 `ISO` 的 `<target_id>` 皆必須嚴格滿足 `ref_id < id`。
- 檔案中**不儲存**任何候選集合。檢查器永遠從根歷史 $H = []$、完整集合 $S([]) = X$、剩餘手數 $d = D$ 出發，沿每條路徑依遊戲規則從零重算候選集合：
  $$S(H) = \{s \in X : \forall (g_i, r_i) \in H,\ f(g_i, s) = r_i\}.$$
- 每一個到達節點 `<id>` 的驗證呼叫，皆須檢查其標註之 `<rem_depth>` 等於當下剩餘手數 $d$。

### 3.2 歷史穩定子（Stabilizer）

給定歷史 $H = [(g_1, r_1), \dots, (g_t, r_t)]$，定義歷史穩定子：
- 若 $H$ 為空（$t = 0$）：$\mathrm{Stab}([]) = G = S_c \times S_p$。$G$ 在 $X$ 上傳遞作用，故任一合法 guess 的軌道即為整個 $X$。
- 若 $t \ge 1$：
  $$\mathrm{Stab}(H) = \{\tau = (\sigma, \rho) \in S_c \times S_p : \forall i \in \{1, \dots, t\},\ \tau(g_i) = g_i\}.$$
- 因為每個 $\tau \in \mathrm{Stab}(H)$ 皆保持 feedback 且固定所有 $g_i$，故 $\tau(S(H)) = S(H)$；若某個代表猜測 $g$ 在 $(S(H), d)$ 下無解，則整個軌道 $\mathrm{Stab}(H) \cdot g$ 內的每個猜測亦無解。

### 3.3 檢查器必須從零重算的 Capacity 上界

對任意候選子集 $T \subseteq X$ 與非負整數 $k$，定義 $\mathrm{cap}_k(T)$ 為「任一允許使用 $X$ 中所有合法 guess 的 $k$ 手自適應策略，在 $T$ 中最多能實際猜中的秘密數」：
- $\mathrm{cap}_0(T) = 0$，$\mathrm{cap}_1(T) = \min(1, |T|)$。
- $\mathrm{cap}_2(T) = \max_{g \in X} |\{f(g, s) : s \in T\}|$（單手 $g$ 在 $T$ 上產生的相異回應數最大值；包含 win 若 $g \in T$）。
- 對 $k \ge 2$：
  $$\mathrm{cap}_k(T) = \max_{g \in X} \left( \mathbf{1}[g \in T] + \sum_{r \in R_{\mathrm{nt}}(p, c)} \mathrm{cap}_{k-1}(T \cap C(g, r)) \right).$$

基本性質：
1. **單調性**：$T \subseteq U \implies \mathrm{cap}_k(T) \le \mathrm{cap}_k(U)$。
2. **對稱不變性**：固定 $g_0 = (0, 1, \dots, p-1)$。對任意 $g \in X$ 與 $r \in R(p, c)$，因 $G$ 在 $X$ 上傳遞作用，有 $\mathrm{cap}_k(C(g, r)) = \mathrm{cap}_k(C(g_0, r))$。
3. **可解性必要條件**：若 $\mathrm{Solv}_k(T)$ 成立，必有 $|T| \le \mathrm{cap}_k(T)$。

檢查器從遊戲規則獨立重算以下數值（皆以 $g_0 = (0, 1, \dots, p-1)$ 計算）：
- 資訊論分支界：$I_1 = 1$，$I_d = \min(1 + |R_{\mathrm{nt}}| \cdot I_{d-1}, N)$。
- 精確 2 手容量：
  - $\mathrm{cap}_2(X) = \min(|R_{\mathrm{nt}}| + 1, N)$；
  - 對每個 $r \in R_{\mathrm{nt}}$，$\mathrm{cap}_2(r) := \mathrm{cap}_2(C(g_0, r))$。
- 精確 3 手容量：
  - $\mathrm{cap}_3(X) = \min\big(1 + \sum_{r \in R_{\mathrm{nt}}} \mathrm{cap}_2(r),\ N\big)$；
  - 對每個 $r \in R_{\mathrm{nt}}$，
    $$\mathrm{cap}_3(r) := \mathrm{cap}_3(C(g_0, r)) = \min\left(|C(g_0, r)|,\ \max_{g_2 \in X} \left(\mathbf{1}[g_2 \in C(g_0, r)] + \sum_{r_2 \in R_{\mathrm{nt}}} \mathrm{cap}_2\big(C(g_0, r) \cap C(g_2, r_2)\big)\right)\right).$$
    （計算 $\max_{g_2 \in X}$ 時可只遍歷 $\mathrm{Stab}([g_0])$ 的軌道代表。）
- 精確 4 手全域容量：
  $$\mathrm{cap}_4(X) = \min\left(1 + \sum_{r \in R_{\mathrm{nt}}} \mathrm{cap}_3(r),\ N\right).$$
- 嚴格 4 手單類容量上界（對每個 $r \in R_{\mathrm{nt}}$）：
  $$\overline{\mathrm{cap}}_4(r) = \min\left(|C(g_0, r)|,\ \mathrm{cap}_4(X),\ \max_{g_2 \in X} \left(\mathbf{1}[g_2 \in C(g_0, r)] + \sum_{r_2 \in R_{\mathrm{nt}}} \min\big(|C(g_0, r) \cap C(g_2, r_2)|,\ \mathrm{cap}_3(r),\ \mathrm{cap}_3(r_2)\big)\right)\right).$$
  其 soundness 來自 $C(g_0, r) \cap C(g_2, r_2)$ 同時為 $C(g_0, r)$ 與 $C(g_2, r_2) \cong C(g_0, r_2)$ 之子集。
- 嚴格 5 手全域容量上界：
  $$\overline{\mathrm{cap}}_5(X) = \min\left(1 + \sum_{r \in R_{\mathrm{nt}}} \overline{\mathrm{cap}}_4(r),\ N\right).$$

對歷史 $H = [(g_1, r_1), \dots, (g_t, r_t)]$，因 $S(H) \subseteq X$ 且對每個 $i$ 有 $S(H) \subseteq C(g_i, r_i) \cong C(g_0, r_i)$，定義歷史相依容量上界 $\mathrm{UB}_{\mathrm{cap}}(d, H)$：

| 剩餘手數 $d$ | $\mathrm{UB}_{\mathrm{cap}}(d, H)$ |
|---|---|
| $0$ | $0$ |
| $1$ | $1$ |
| $2$ | $\min\big(\mathrm{cap}_2(X),\ \min_i \mathrm{cap}_2(r_i)\big)$ |
| $3$ | $\min\big(\mathrm{cap}_3(X),\ \min_i \mathrm{cap}_3(r_i)\big)$ |
| $4$ | $\min\big(\mathrm{cap}_4(X),\ \min_i \overline{\mathrm{cap}}_4(r_i)\big)$ |
| $5$ | $\overline{\mathrm{cap}}_5(X)$ |
| $\ge 6$ | $I_d$ |

註：當 $H = []$（空歷史）時，上表中對 $i$ 的最小值不生效，故對 $d \in \{2, 3, 4\}$ 有 $\mathrm{UB}_{\mathrm{cap}}(d, []) = \mathrm{cap}_d(X)$（其餘深度依表給出）。若對某狀態有 $|S(H)| > \mathrm{UB}_{\mathrm{cap}}(d, H)$，則必有 $|S(H)| > \mathrm{cap}_d(S(H))$，故 $\neg \mathrm{Solv}_d(S(H))$。

### 3.4 七種節點規則之格式與語意

在當前狀態 $(H, S = S(H), d)$ 驗證節點 `<id>` 時，規則 `<RULE>` 與其驗證條件如下：

1. **`BASE0`**（無參數）
   - 條件：$d = 0$ 且 $|S| \ge 1$。
2. **`BASE1`**（無參數）
   - 條件：$d = 1$ 且 $|S| \ge 2$。
3. **`BASE2`**（無參數）
   - 條件：$d = 2$ 且 $\neg \mathrm{Solv}_2(S)$。
   - 檢查器必須確認：對每一個合法猜測 $g \in X$（可利用 $\mathrm{Stab}(H)$ 軌道代表化簡），存在非終止回應 $r \in R_{\mathrm{nt}}$ 使得 $|S \cap C(g, r)| \ge 2$（即不存在任一猜測能使 $S$ 中所有秘密得到兩兩相異的回應）。
4. **`BASE3`**（無參數）
   - 條件：$d = 3$ 且 $\neg \mathrm{Solv}_3(S)$。
   - 檢查器必須確認：對每一個合法猜測 $g \in X$（可利用 $\mathrm{Stab}(H)$ 軌道代表化簡），存在非終止回應 $r \in R_{\mathrm{nt}}$ 使得子集合 $B = S \cap C(g, r)$ 不滿足 $\mathrm{Solv}_2(B)$（可用 $|B| > \mathrm{UB}_{\mathrm{cap}}(2, H \mathbin{\Vert} [(g, r)])$ 快速拒絕，其餘則窮舉檢查 $\neg \mathrm{Solv}_2(B)$）。
5. **`CAP`**（無參數）
   - 條件：$|S| > \mathrm{UB}_{\mathrm{cap}}(d, H)$。
6. **`BRANCH <K> <g_1>@<r_1>-><cid_1> ... <g_K>@<r_K>-><cid_K>`**
   - 語法：$K \ge 1$ 為整數，後方恰有 $K$ 筆項目；每個 `<g_i>` 為合法 0 起算逗號分隔 code，`<r_i>` 屬於 $R_{\mathrm{nt}}(p, c)$，`<cid_i>` 為嚴格小於 `<id>` 的節點 ID。
   - 條件：
     1. $d \ge 1$。
     2. **軌道完備覆蓋**：重算 $\mathrm{Stab}(H)$，確認所有 $K$ 個代表的軌道聯集覆蓋全部合法猜測：
        $$\bigcup_{i=1}^{K} \mathrm{Stab}(H) \cdot g_i = X.$$
     3. **子節點驗證**：對每一筆 $(g_i, r_i, \mathrm{cid}_i)$，重算子集合 $S_i = S \cap C(g_i, r_i)$，並於擴展歷史 $H_i = H \mathbin{\Vert} [(g_i, r_i)]$、剩餘手數 $d - 1$ 下遞迴驗證節點 $\mathrm{cid}_i$。
     4. 所有子節點通過後，記錄此 `BRANCH` 節點已驗證狀態 `verified[id] = (d, S)`，供後續 `ISO` 節點引用。
7. **`ISO <target_id> <sigma_csv> <rho_csv>`**
   - 語法：`<target_id>` 為嚴格小於 `<id>` 的 `BRANCH` 節點 ID；`<sigma_csv>` 為單行排列記法（1-line notation）$\sigma(0),\sigma(1),\dots,\sigma(c-1)$（$0,\dots,c-1$ 之逗號分隔排列）；`<rho_csv>` 為單行排列記法 $\rho(0),\rho(1),\dots,\rho(p-1)$（$0,\dots,p-1$ 之逗號分隔排列）。
   - 條件：
     1. $\sigma$ 為 $\Sigma_c$ 之雙射、$\rho$ 為 $\{0, \dots, p-1\}$ 之雙射，依第 1 節左作用 $(\tau(x))_{\rho(j)} = \sigma(x_j)$ 構成 $\tau = (\sigma, \rho) \in S_c \times S_p$。
     2. `target_id` 必須為 `BRANCH` 節點，且在自 `ROOT` 出發、依各 `BRANCH` 項目順序進行的深度優先遍歷中，已先完成驗證並記錄 `verified[target_id] = (d_target, S_target)`，且滿足 $d_{\mathrm{target}} \ge d$。（平行檢查器若平行展開分支，必須先確認所引用之 `target_id` 在此 DFS 序下早於當前節點且已驗證完成。）
     3. 檢查器重算 $\tau(S)$ 並確認包含關係 $S_{\mathrm{target}} \subseteq \tau(S)$。（因 $\neg \mathrm{Solv}_{d_{\mathrm{target}}}(S_{\mathrm{target}})$、$d_{\mathrm{target}} \ge d$ 與單調性，推得 $\neg \mathrm{Solv}_d(\tau(S))$，再由對稱性推得 $\neg \mathrm{Solv}_d(S)$。）

**節點共用與快取禁止規則**：
- 無狀態葉節點（`BASE0`、`BASE1`、`BASE2`、`BASE3`、`CAP`）可在 DAG 中被多個父節點共用同一 `<id>`；檢查器在每次經由不同路徑到達此類葉節點時，皆必須針對該路徑當下的具體 $(H, S(H), d)$ 重新驗證，不可依節點 ID 跳過。
- `BRANCH` 與 `ISO` 節點同樣不得僅憑節點 ID 跳過重算；若同一 `BRANCH` 節點被重訪，必須於當下具體狀態重驗，且唯有當 `verified[target_id]` 明確對應唯一已驗證之 `BRANCH` 狀態時，後續 `ISO` 才可引用之。

---

## 4. 現有 `ab-proof` certificate 清單與驗證指令

以下檔案位於 `ab-proof/` 目錄下（對應同 lane 獨立檢查器 `ab-verifier`）：

| 宣稱 | 檔案 | 驗證指令 |
|---|---|---|
| `ab(5,5) ≤ 6` | `results/ab_5_5/ab_5_5_upper_d6.strategy.cert` | `ab-verifier verify-upper <檔案>` |
| `ab(5,6) ≤ 6` | `results/ab_5_6/ab_5_6_upper_d6.strategy.cert` | `ab-verifier verify-upper <檔案>` |
| `ab(5,7) ≤ 6` | `results/ab_5_7/ab_5_7_upper_d6.strategy.cert` | `ab-verifier verify-upper <檔案>` |
| `ab(5,8) ≤ 7` | `results/ab_5_8/ab_5_8_upper_d7.strategy.cert` | `ab-verifier verify-upper <檔案>` |
| `ab(5,9) ≤ 7` | `results/ab_5_9/ab_5_9_upper_d7.strategy.cert` | `ab-verifier verify-upper <檔案>` |
| `ab(5,10) ≤ 7` | `results/ab_5_10/ab_5_10_upper_d7.strategy.cert` | `ab-verifier verify-upper <檔案>` |
| `ab(5,10) ≤ 8` | `results/ab_5_10/ab_5_10_upper_d8.strategy.cert` | `ab-verifier verify-upper <檔案>` |
| `ab(5,5) ≥ 6` | `results/ab_5_5/ab_5_5_lower_d5.refute.cert` | `ab-verifier verify-lower <檔案>` |
| `ab(5,6) ≥ 6` | `results/ab_5_6/ab_5_6_lower_d5.refute.cert` | `ab-verifier verify-lower <檔案>` |
| `ab(5,7) ≥ 6` | `results/ab_5_7/ab_5_7_lower_d5.refute.cert` | `ab-verifier verify-lower <檔案>` |
| `ab(5,8) ≥ 7` | `results/ab_5_8/ab_5_8_lower_d6.refute.cert` | `ab-verifier verify-lower <檔案> --threads 8` |
| `ab(5,9) ≥ 7` | `results/ab_5_9/ab_5_9_lower_d6.refute.cert` | `ab-verifier verify-lower <檔案> --threads 8` |
| `ab(5,10) ≥ 7` | `results/ab_5_10/ab_5_10_lower_d6.refute.cert` | `ab-verifier verify-lower <檔案> --threads 8` |
| `ab(5,11) ≤ 8` | `results/ab_5_11/ab_5_11_upper_d8.strategy.cert` | `ab-verifier verify-upper <檔案>` |
| `ab(5,11) ≥ 7` | `results/ab_5_11/ab_5_11_lower_d6.refute.cert` | `ab-verifier verify-lower <檔案> --threads 8` |
