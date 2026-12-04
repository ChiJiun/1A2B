# SPEC：定義與 `ab5` 的 certificate 格式

本檔只描述「宣稱是什麼、檔案長什麼樣、檢查器必須確認什麼」，不含任何實作。目的是讓人只憑本檔就能從零寫出檢查器。

## 1. 定義

- 參數 `p`、`c`，`1 ≤ p ≤ c`。symbol 是 `1..c`。code 是由相異 symbol 組成的長度 `p` 序列。`X` 是所有 code 的集合，`N = c!/(c−p)!`。
- 檔案裡 symbol 用一個字元表示：`1`–`9`，接著 `A` = 10、`B` = 11，依此類推。
- feedback：對 guess `g` 與 secret `s`，`A` = 位置 `i` 使 `g_i = s_i` 的個數；`B` = `g` 與 `s` 共有的 symbol 個數減去 `A`。寫作 `aAbB`，例如 `0A3B`。`pA0B` 稱為 win。
- 遊戲：secret `s ∈ X`。每一手可以猜 `X` 中任何 code（不限於與先前回應相容的 code），得到 `f(g, s)`。猜中 `s` 本身才結束，猜中的那一手也算一手。
- `Solv_k(S)`，`S ⊆ X`：`Solv_0(S)` 當且僅當 `S` 是空集合。對 `k ≥ 1`，`Solv_k(S)` 當且僅當 `S` 是空集合，或存在 `g ∈ X`，使得對每個不是 win 的回應 `r`，cell `{s ∈ S : f(g, s) = r}` 滿足 `Solv_{k−1}`。
- `ab(p, c)` 是使 `Solv_k(X)` 成立的最小 `k`。
- `g1 = (1, 2, …, p)`。`C(g1, r) = {s ∈ X : f(g1, s) = r}` 稱為第一手的回應類。

## 2. 上界 certificate：策略樹

宣稱：`ab(p, c) ≤ D`。檔案例：`out/strategy_5_10.txt`。

```
# 註解行以 # 開頭
id depth guess nchild resp:child resp:child ...
0 1 12345 4 1A4B:1 0A5B:50 2A3B:97 3A2B:119
```

- 第一個節點是根。`child` 是另一個節點的 `id`。`depth` 與 `nchild` 只是提示。
- 檢查器必須確認：
  1. 每個 `guess` 是合法的 code。
  2. 對 `X` 中每一個 secret `s`，從根開始走：若節點的 guess 等於 `s` 就停；否則算出 `r = f(guess, s)`，該節點必須有 `r` 的分支，走到那個 child。
  3. 每個 secret 用掉的手數都不超過 `D`，而且一定會停。

## 3. 下界 certificate：反證 log

宣稱：第一手的回應類 `C(g1, (A,B))` 不滿足 `Solv_K`，`K` 是 4 或 5。
由此得到 `ab(p, c) ≥ K + 2`：symbol 的重新命名與位置的重排都保持 feedback，而且能把任何 code 換成 `g1`，所以第一手可以假設是 `g1`；若 `Solv_{K+1}(X)` 成立，每個回應類都必須滿足 `Solv_K`。

檔案例：`out/refutation_5_8_0A3B_k5.merged.cert`（`K = 5`）、`out/refutation_5_5_1A4B_k4.cert`（`K = 4`）。

```
# AB(5,8) refutation log: class 0A3B of the first guess, 5 guesses left. ...
G2 21467 |Stab|=2 reps3=3480 BUCKET 0A3B SIZE 462
  12345 0A3B S
  58124 1A3B D
  ...
END 21467 0A3B REFUTED
```

- 一個區塊從 `G2 <g2> … BUCKET <r2> SIZE <n>` 到 `END <g2> <r2> REFUTED`。它宣稱 `B2 = {s ∈ 回應類 : f(g2, s) = r2}` 不滿足 `Solv_{K−1}`。
- 區塊內每一行 `<g3> <r3> <X>` 宣稱 `B3 = {s ∈ B2 : f(g3, s) = r3}` 不滿足 `Solv_{K−2}`，理由 `X` 是：
  - `S`：`|B3|` 超過 capacity。`K = 5` 時是 `m3(r3)`，`K = 4` 時是 `m2(r3)`。
  - `N`：`r3` 不是 win 且 `B3 = B2`（這一手沒有分割 `B2`）。
  - `D`：檢查器自己做 exhaustive search，確認 `B3` 不滿足 `Solv_{K−2}`。
- `|Stab|=`、`reps3=`、`SIZE` 都只是提示。`END` 不是 `REFUTED` 的區塊不屬於 certificate，必須忽略。

### 3.1 檢查器需要重算的量

- 對稱群 `G1`：位置的排列 `π`，同時把 symbol `1..p` 依 `π` 重新命名（使 `g1` 不動），再乘上 symbol `p+1..c` 的任意排列。`|G1| = p!·(c−p)!`。每個元素保持 feedback、固定 `g1`，所以把每個回應類映到自己。
- 對 `T ⊆ X`，`d(T)` 是單一 guess 在 `T` 上能得到的相異回應個數的最大值。
- `m2(r) = d(C(g1, r))`。
- `m3(r)` 是對所有 guess `g` 取最大值的 `Σ_q w(q)`，其中 `cell_q = {s ∈ C(g1, r) : f(g, s) = q}`；`q` 是 win 時 `w(q) = |cell_q|`，否則 `w(q) = d(cell_q)`。
- `M(4) = 1 + Σ_{r ≠ win} m3(r)`。
- 用到的事實：任何 guess `g` 的回應類 `C(g, r)` 的子集，若滿足 `Solv_2` 則大小不超過 `m2(r)`，若滿足 `Solv_3` 則不超過 `m3(r)`；任何滿足 `Solv_4` 的集合大小不超過 `M(4)`。

### 3.2 檢查器必須確認的事

對 `G1` 作用下的每一個第二手軌道（取一個代表 `g2` 即可），以下三者至少一項成立：

1. `g2` 在回應類上有一個非 win 的 cell 太大：`K = 5` 時大於 `M(4)`，`K = 4` 時大於 `m3(q)`，`q` 是該 cell 的回應。
2. `g2` 不分割回應類：某個非 win 回應的 cell 等於整個回應類。
3. 該軌道中有一個 `g2'` 具有 `REFUTED` 區塊，而且：
   - 區塊的 `B2` 由檢查器重算；
   - 區塊列出的第三手，在固定 `g1` 與 `g2'` 的子群作用下，涵蓋 `X` 的每一個軌道；
   - 每一行依其理由逐行通過。

第 2 項與 `N` 行為什麼可以跳過：`Solv_k` 對 `k` 單調。若一個集合滿足 `Solv_K`，取使它成立的最小 `k`，那個最佳策略的第一手一定有分割，所以只需要否決有分割的 guess。

## 4. 現有 certificate 與指令

| 宣稱 | 檔案 | 指令 |
|---|---|---|
| ab(5,c) ≤ 6、6、6、7、7、7、8（c = 5…11） | `out/strategy_5_c.txt` | `python3 src/verify_strategy.py 5 c out/strategy_5_c.txt` |
| ab(5,5) ≥ 6 | `out/refutation_5_5_1A4B_k4.cert` | `python3 src/verify_refutation.py 5 5 <檔案> 1 4 4` |
| ab(5,6) ≥ 6 | `out/refutation_5_6_0A4B_k4.cert` | `… 5 6 <檔案> 0 4 4` |
| ab(5,7) ≥ 6 | `out/refutation_5_7_0A3B_k4.cert` | `… 5 7 <檔案> 0 3 4` |
| ab(5,8) ≥ 7 | `out/refutation_5_8_0A3B_k5.merged.cert` | `… 5 8 <檔案> 0 3` |
| ab(5,9) ≥ 7 | `out/refutation_5_9_0A3B_k5.cert` | `… 5 9 <檔案> 0 3` |
| ab(5,10) ≥ 7 | `out/refutation_5_10_0A2B_k5.cert` | `… 5 10 <檔案> 0 2` |

`Solv_k` 對 `k` 單調，所以排除 `K + 1` 手也就排除了更少的手數：`K = 5` 的 log 給出 `ab ≥ 7`，`K = 4` 的 log 給出 `ab ≥ 6`。
