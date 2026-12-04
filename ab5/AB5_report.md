# Exact Worst-Case Complexity of Five-Peg Generalized AB Games Without Repetition

第一階段報告：$p=5$，$5\le c\le10$；AB(5,9) 是第一個 benchmark，不是唯一目標。
範圍：不可重複、完整 $(A,B)$ feedback、exact worst-case、必須實際猜中。repetition、partial feedback 等變體不在這一階段；average-case 留到第二階段。

## 0. 結果一覽

**主表【專屬 $(5,c)$，電腦輔助】**

| $c$ | $N$ | $ab(5,c)$ | 下界怎麼來 | 上界怎麼來 | 狀態 |
|---|---|---|---|---|---|
| 5 | 120 | **6** | 1A4B 類（45）4 手內解不完 | 6 手樹，逐一模擬 | exact；與文獻一致 |
| 6 | 720 | **6** | 純計數：$720>\overline M(5)=700$ | 6 手樹 | exact |
| 7 | 2520 | **6** | 0A3B 類（640）4 手內解不完 | 6 手樹 | exact |
| 8 | 6720 | **7** | 0A3B 類（1920）5 手內解不完；獨立檢查通過 | 7 手樹 | exact |
| 9 | 15120 | **7** | 0A3B 類（3840）5 手內解不完；四個實作吻合 | 7 手樹 | exact |
| 10 | 30240 | **7** | 0A2B 類（7800）5 手內解不完；獨立檢查通過 | 7 手樹（19 個回應類分別搜尋後合併） | exact |
| 11 | 55440 | 7 或 8 | 0A2B 類（15600）5 手內解不完：每個第二手都留下超過 $M(4)=2472$ 的 cell | 8 手樹 | 只有上下界 |

也就是 $ab(5,c)=6,6,6,7,7,7$（$c=5,\dots,10$）。就這次查到的文獻，$c=6,\dots,10$ 的值都沒有已發表的結果（§9）。

**這份報告和第一版的差別**

1. **理論改寫成一般 $AB(p,c)$**（§1–§2）：一般引理 G0–G13（G12 引自文獻），每條標明【一般】；所有只對特定 $(p,c)$ 成立的數字都標【專屬】並集中在 §3。第一版的 Theorem A、B、C 是 $(5,9)$ 專屬，不是一般定理。
2. **一條新的一般定理**（G13）：$k$ 手的 capacity $M(k;p,c)$ 在 $c\ge kp$ 之後不再增加。它說明了為什麼 pigeonhole 型的下界只在小 $c$ 有力。
3. **$p=5$ 的整列**（§3），以及它和 $p=2,3,4$ 的比較（§5）：$p=3,4,5$ 在 $p\le c\le2p$ 的 15 個值全部符合 $ab(p,c)=p+1+\lfloor(c-p)/3\rfloor$，但這條公式在 $(3,8)$、$(4,12)$ 失效，所以它是有適用範圍的猜想，不是定理。
4. **可解性的邊界**（§4、§6）：每個 plateau 的第一格下界最難、最後一格上界最難；$c\le10$ 的值都定得出來，$c=11$ 目前只有上下界 $7\le ab(5,11)\le8$。
5. **通用程式與檢查器**（§7、§8）：一份 `abpc.c` 處理所有 $(p,c)$，重現了文獻中 $p=2,3,4$、$c\le10$ 的全部 24 個值。

**證據等級。** 一般引理是紙筆證明。各 $(p,c)$ 的值是電腦輔助的：下界是 sound pruning 下的 exhaustive search，上界是明確的策略樹；兩者都另有不共用程式碼的檢查器（§3.3 列出每一格被檢查到什麼程度）。沒有任何一項經過 proof assistant 驗證。

## 1. 一般 AB(p,c) 的形式化

以下 $1\le p\le c$ 固定。凡標【一般】的敘述對所有 $(p,c)$ 成立；標【專屬 $(p,c)$】的是對特定參數的有限計算，不可當成一般定理引用。

**碼與 feedback。** $\Sigma_c=\{1,\dots,c\}$，$X=X_{p,c}=\{x\in\Sigma_c^{\,p}: x_i\ne x_j\}$，$N(p,c)=|X|=c!/(c-p)!$。secret 與 guess 都取自 $X$。
$$f(g,s)=(A,B),\qquad A=\#\{i: g_i=s_i\},\qquad B=\lvert\mathrm{set}(g)\cap\mathrm{set}(s)\rvert-A .$$
$R_{p,c}=f(X\times X)$，$\mathrm{win}=(p,0)$，$C(g,r)=\{s\in X: f(g,s)=r\}$。

**State、strategy、目標。** 歷史 $h=((g_1,r_1),\dots,(g_t,r_t))$ 的 state 是 $S(h)=\bigcap_i C(g_i,r_i)$。strategy 把每個尚未 win 的歷史映到下一手（不必與歷史相容）。必須實際猜中才算結束，猜中的那一手計入手數。
$$ab(p,c)=\min_\sigma\max_{s\in X}\mathrm{cost}_\sigma(s).$$

**可解性。** $\mathrm{Solv}_0(S)\iff S=\emptyset$；$k\ge1$ 時
$$\mathrm{Solv}_k(S)\iff\exists g\in X\ \forall r\in R_{p,c}\setminus\{\mathrm{win}\}:\ \mathrm{Solv}_{k-1}\big(S\cap C(g,r)\big).$$
於是 $\mathrm{Solv}_1(S)\iff|S|\le1$，$\mathrm{Solv}_2(S)\iff$ 有某個 $g$ 使 $f(g,\cdot)$ 在 $S$ 上單射。

**G0【一般，證明】** $ab(p,c)=\min\{k:\mathrm{Solv}_k(X)\}$；且 (a) $S'\subseteq S,\ \mathrm{Solv}_k(S)\Rightarrow\mathrm{Solv}_k(S')$，(b) $\mathrm{Solv}_k(S)\Rightarrow\mathrm{Solv}_{k+1}(S)$。
*證明。* 策略樹與 $\mathrm{Solv}$ 的見證互相展開；(a)(b) 對 $k$ 歸納、沿用同一見證。∎

## 2. 一般結構引理

**G1（可達回應）【一般，證明】** 令 $k_0=\max(0,2p-c)$。
$$R_{p,c}=\{(A,B): A,B\ge0,\ k_0\le A+B\le p\}\setminus\{(p-1,1)\},\qquad |R_{p,c}|=\tbinom{p+2}{2}-\tbinom{k_0+1}{2}-1 .$$
特別地 $c\ge2p$ 時 $|R_{p,c}|=p(p+3)/2$，與 $c$ 無關。
*證明。* 兩個 $p$ 元子集在 $c$ 元集合中至少交 $2p-c$ 個元素。$A=p-1$ 且 symbol 全同時，最後一個 symbol 只能落在最後一個位置，故 $(p-1,1)$ 不可達。其餘由 G2 的類別大小為正得到。∎

**G2（類別大小）【一般，證明】** 對 $k=A+B$，
$$|C(g,(A,B))|=\binom pk\binom{c-p}{p-k}\cdot\binom kA\sum_{j=0}^{k-A}(-1)^j\binom{k-A}{j}(p-A-j)! ,$$
與 $g$ 無關。前兩個因子選共有與非共有的 symbol；後一個因子是「$k$ 個共有 symbol 中恰有 $A$ 個在原位」的排列數（排容）。它只在 $k=p,\ A=p-1$ 時為 0。

**G3（對稱與第一手）【一般，證明】** $G=S_c\times S_p$ 以「置換 symbol、置換位置」作用在 $X$ 上，$f(\tau g,\tau s)=f(g,s)$，作用遞移。因此 $\mathrm{Solv}_k(\tau S)\iff\mathrm{Solv}_k(S)$，且
$$\mathrm{Solv}_k(X)\iff\forall r\ne\mathrm{win}:\ \mathrm{Solv}_{k-1}\big(C(g_1,r)\big),\qquad g_1=(1,2,\dots,p).$$

**G4（第二手軌道數）【一般，證明】** $\mathrm{Stab}_G(g_1)\cong S_p\times S_{c-p}$，階為 $p!\,(c-p)!$。$X$ 在它之下的軌道與「$[p]$ 上的 partial injection 的共軛類、且無定義點不超過 $c-p$ 個」一一對應，個數為
$$o(p,c)=\#\{(\lambda,\mu):\ |\lambda|+|\mu|=p,\ \ell(\mu)\le c-p\},$$
其中 $\lambda$ 是 cycle type、$\mu$ 是 path type（每條 path 恰有一個無定義點，對應一個新 symbol）。$c\ge2p$ 時 $o(p,c)=\sum_{j=0}^{p}\mathrm{part}(j)\,\mathrm{part}(p-j)$：$p=2,3,4,5$ 分別是 5、10、20、36。

**G5（state stabilizer）【一般，證明】** 對 state $S=\bigcap_iC(g_i,r_i)$ 與 $H=\bigcap_i\mathrm{Stab}_G(g_i)$：$\tau\in H\Rightarrow\tau S=S$，且 $g$ 是 $\mathrm{Solv}_k(S)$ 的見證 $\iff\tau g$ 是。下一手只需取 $H$-軌道代表。

**G6（capacity 遞迴）【一般，證明】** 令 $\mathrm{cap}_k(T)=\max\{|S|:S\subseteq T,\ \mathrm{Solv}_k(S)\}$，$M(k;p,c)=\mathrm{cap}_k(X_{p,c})$，$m_k(r)=\mathrm{cap}_k(C(g_1,r))$。則
$$\mathrm{cap}_1(T)=\min(1,|T|),\quad \mathrm{cap}_2(T)=\max_g|f(g,T)|,\quad \mathrm{cap}_{k+1}(T)=\max_{g}\Big([g\in T]+\sum_{r\ne\mathrm{win}}\mathrm{cap}_k(T\cap C(g,r))\Big).$$
*證明。* ($\le$) 以 $g$ 為第一手可解的 $S\subseteq T$，每個 $S\cap C(g,r)$ 在 $k$ 手內可解。($\ge$) 各 cell 取最大可解子集再聯集。∎

**G7（capacity 剪枝）【一般，證明】** 若 state $S$ 的歷史含 $(g,r)$ 且 $\mathrm{Solv}_k(S)$，則 $|S|\le m_k(r)\le M(k;p,c)$。更一般地，對歷史的任一子集 $J$：$|S|\le\mathrm{cap}_k\big(\bigcap_{i\in J}C(g_i,r_i)\big)$，右邊只依賴 $(g_i)_{i\in J}$ 的 $G$-軌道與回應。

**G8（值＝capacity 飽和）【一般，證明】** $ab(p,c)=\min\{k: M(k;p,c)=N(p,c)\}$；等價地 $M(k)=1+\sum_{r\ne\mathrm{win}}m_{k-1}(r)$，而 $ab(p,c)>k$ 若且唯若某個 $r$ 滿足 $m_{k-1}(r)<|C(g_1,r)|$。
這把「下界」統一成一件事：算出（或上界）capacity。只用 $M(2)=|R|$ 的幾何級數是最粗的版本；精確算到第 $j$ 層、其上用 $\min(|C_r|,\cdot)$ 遞推，得到上界序列 $\overline M_j(k)$；$j\to k$ 時就是 exact search。

**G9（capacity 對 $c$ 單調且有界）【一般，證明】** $M(k;p,c)\le M(k;p,c+1)\le\sum_{i=0}^{k-1}\big(\tfrac{p(p+3)}2-1\big)^i$。因此極限 $M_\infty(k;p)=\lim_{c\to\infty}M(k;p,c)$ 存在，且對足夠大的 $c$ 取到。
*證明。* $X_{p,c}\subset X_{p,c+1}$，兩者上的 feedback 一致，所以 $AB(p,c)$ 中可解的集合在 $AB(p,c+1)$ 中以同樣的 guess 可解；上界是 G1 的回應數。∎
**推論。** $ab(p,c)\ge\min\{k:M_\infty(k;p)\ge N(p,c)\}$。因為 $N(p,c)\sim c^p$ 而 $M_\infty(k;p)$ 對 $k$ 至多指數成長，capacity 型下界對大 $c$ 只給 $\Theta(\log c)$，它只在小 $c$（約 $c\lesssim2p$）有力。

**G10（symbol 集合已知）【一般，證明】** 若 $T$ 中所有 secret 的 symbol 集合同為 $U$，則任何一手在 $T$ 上至多 $p$ 種回應，故 $\mathrm{cap}_k(T)\le p^{\,k-1}$。
*證明。* $A'+B'=|\mathrm{set}(g')\cap U|=:k'$ 在 $T$ 上為常數；$k'=p$ 時 $A'\in\{0,\dots,p-2,p\}$，$k'<p$ 時 $A'\in\{0,\dots,k'\}$，都至多 $p$ 個值。∎

**G11（不分割的 guess 不需要）【一般，證明】** 若 $|S|\ge2$ 且 $\mathrm{Solv}_k(S)$，則存在見證 $g$ 使 $S$ 不整個落在同一個非 win 的 cell。
*證明。* 取最小的 $k'\le k$ 使 $\mathrm{Solv}_{k'}(S)$ 及其見證 $g$。若 $S$ 整個落在一個非 win cell，則 $\mathrm{Solv}_{k'-1}(S)$，矛盾；由 G0(b)，$g$ 也是 $\mathrm{Solv}_k(S)$ 的見證。∎

**G12（空回應遞迴；引自文獻）【一般】** $c\ge 2p$ 時，對手對第一手回答 $(0,0)$ 後，剩下的是「secret 取自 $c-p$ 個 symbol、guess 可另外使用已排除的 symbol 當空白」的賽局 $AB_*(p,c-p)$，故 $ab(p,c)\ge1+ab_*(p,c-p)$，並可迭代成 $ab(p,c)\ge\lfloor(c-c_0)/p\rfloor+ab_*(p,c_0)$（[Jäger & Peczarski 2015](https://doi.org/10.1016/j.dam.2014.10.032)）。這是大 $c$ 時斜率 $1/p$ 的線性下界來源，與 G6–G9 的 capacity 下界互補。注意 $ab_*\le ab$，所以它不直接給出 $ab(p,c+p)\ge ab(p,c)+1$。

**G13（capacity 在 $c=kp$ 飽和）【一般，證明；本研究新增】** 對所有 $k\ge1$ 與 $c\ge kp$：
$$M(k;p,c)=M(k;p,kp)=M_\infty(k;p).$$
*證明。* 由 G9 只需證 $c\ge kp\Rightarrow M(k;p,c+1)\le M(k;p,c)$。把 G6 的遞迴展開成一棵深度 $k-1$ 的 guess 樹：樹的值是「$g\in T$ 的節點數」加上「第 $k-1$ 手之後非空的 cell 數」，$M(k;p,c+1)$ 是所有樹的最大值。遞迴中出現的 $T$ 都是完整的 state $\bigcap_iC(g_i,r_i)$，所以 G5 適用：對固定歷史中所有 guess 的 $\tau$，$T\cap C(\tau g,r)=\tau(T\cap C(g,r))$ 而 cap 在 $G$ 下不變，因此每個節點的 guess 可改成「新 symbol 取歷史中未用過的最小者」而不改變樹的值。於是沿任一條路徑，前 $t$ 手用到的 symbol 恰是某個起始段 $\{1,\dots,u_t\}$，$u_t\le tp$；整棵樹的 guess 只用 $\{1,\dots,(k-1)p\}\subseteq\{1,\dots,c\}$，都是 $X_{p,c}$ 的元素。把同一棵樹放到 $AB(p,c)$：各節點的 state 變成 $T\cap X_{p,c}$，$[g\in T]$ 不變；若葉上的 $T\ne\emptyset$，取 $s\in T$，$s$ 至多用到 $p$ 個 $\{u+1,\dots,c+1\}$ 中的 symbol，而 $c-u\ge c-(k-1)p\ge p$，所以存在只動未用 symbol 的置換把 $s$ 送進 $X_{p,c}$，且它保持 $T$，故 $T\cap X_{p,c}\ne\emptyset$。樹的值在 $AB(p,c)$ 中不減，由 G6 的 ($\ge$) 方向得 $M(k;p,c)\ge M(k;p,c+1)$。∎
同樣的論證給出類別 capacity 的飽和：$c\ge(k+1)p$ 時 $m_k(r)$ 不再隨 $c$ 改變。
**數值核對【專屬】：** $M_\infty(2;p)=p(p+3)/2$（G1）；$M(3;2,c)=14,15,15,15,15,15$（$c=5,\dots,10$），$M(4;2,c)=32,33,33,33$（$c=7,\dots,10$），$M(3;3,c)=51,52,52$（$c=8,9,10$）。在這些例子裡門檻 $c=kp$ 是緊的（$c=kp-1$ 時嚴格較小）；門檻是否永遠是緊的，未證。
**推論。** 純 capacity 型的下界在 $c\ge kp$ 之後不再因 $c$ 變大而變強，只能靠 $N(p,c)$ 增大；要得到大 $c$ 的線性下界必須改用 G12 那一類的對手論證。

## 3. $p=5$ 的精確值【專屬 $(5,c)$，電腦輔助】

這一節的每個數字都是對特定 $(5,c)$ 的有限計算。下界的形式一律是 G3：「第一手 $(1,2,3,4,5)$ 的某個回應類 $C(g_1,r)$ 在 $D-1$ 手內解不完，所以 $ab(5,c)>D$」。上界一律是一棵明確的策略樹，由 `verify_strategy.py` 對全部 $N$ 個 secret 逐一模擬。

### 3.1 基本量與 capacity

| $c$ | $N$ | $\lvert R\rvert$ | $\lvert\mathrm{Stab}(g_1)\rvert$ | 第二手軌道 | $M(2)$ | $M(3)$ | $M(4)$ | $\overline M(5)$ | $\overline M(6)$ |
|---|---|---|---|---|---|---|---|---|---|
| 5 | 120 | 5 | 120 | 7 | 5 | 18 | 56 | 120 | 120 |
| 6 | 720 | 10 | 120 | 19 | 10 | 60 | 245 | 700 | 720 |
| 7 | 2520 | 14 | 240 | 28 | 14 | 128 | 716 | 2520 | 2520 |
| 8 | 6720 | 17 | 720 | 33 | 17 | 181 | 1306 | 6106 | 6720 |
| 9 | 15120 | 19 | 2880 | 35 | 19 | 218 | 1853 | 11199 | 15120 |
| 10 | 30240 | 20 | 14400 | 36 | 20 | 237 | 2226 | 16970 | 30240 |
| 11 | 55440 | 20 | 86400 | 36 | 20 | 251 | 2472 | 21900 | 55440 |

$M(2),M(3),M(4)$ 是 exact；$\overline M(5),\overline M(6)$ 是 G8 的遞迴上界。$\lvert R\rvert$ 與軌道數符合 G1、G4 的公式。$\overline M(k)=N$ 表示這一層的純計數已經失效，必須看類別內部。各回應類的大小、$m_2$、$m_3$ 在 `out/capacity_p5.csv`。

### 3.2 逐案

**$ab(5,5)=6$。** 下界：$N=120>M(4)=56$ 排除 4 手；1A4B 類（45 個候選）4 手內解不完（exhaustive，瞬間），排除 5 手。上界：6 手樹，各深度的 secret 數為 1、2、10、35、65、7。與文獻的值一致（[Jäger & Peczarski 2015](https://doi.org/10.1016/j.dam.2014.10.032)）。

**$ab(5,6)=6$。** 下界完全是計數：$N=720>\overline M(5)=700$，其中 700 來自 exact 的 $M(4)=245$。這是 $p=5$ 唯一不需要任何搜尋的下界。上界：6 手樹，深度分布 1、4、28、160、395、132。

**$ab(5,7)=6$。** 下界：$N=2520>M(4)=716$ 排除 4 手；0A3B 類（640 個候選）4 手內解不完（exhaustive，瞬間），排除 5 手。這裡 $\overline M(5)=N$，純計數看不出來。上界：6 手樹，深度分布 1、5、51、516、1367、580。

**$ab(5,8)=7$。** 下界：$N=6720>\overline M(5)=6106$ 排除 5 手；0A3B 類（1920 個候選）5 手內解不完，排除 6 手。後者是這次最重的計算：33 個第二手軌道中 1 個由大小排除、1 個不分割，其餘 31 個各有一個見證 cell（都是 $g_2$ 的 0A3B cell，462 到 1176 個候選），其所有第三手軌道被逐一否決，共 21,876 行 S、44,377 行 D；`abpc` 單核 566 秒，11,314,531 次分離測試。獨立檢查器重做全部檢查，641 秒，結論 VERIFIED。上界：7 手樹（7,076 個節點），深度分布 1、6、61、884、3228、2480、60。

**$ab(5,9)=7$（第一個 benchmark）。** 下界：$N=15120>\overline M(5)=11199$ 排除 5 手；0A3B 類（3840 個候選）5 手內解不完，排除 6 手：35 個第二手軌道中 4 個由大小排除、1 個不分割，其餘 30 個共 70,375 行 S、24,936 行 D。這個反證現在有四個實作互相吻合：第一階段的 `solver2.c`、它的 numpy 檢查器、通用的 `abgen.c`，以及這次的 `abpc.c`（177 秒，S／D 行數與 `solver2` 完全相同）。上界：7 手樹；第一階段的樹有 15,820 個節點，深度分布 1、2、62、1188、5760、7004、1103。細節在第一階段報告 `ab59/AB59_report.md`（其中的 Theorem A、B、C 與 Proposition 4.4 都是 $(5,9)$ 專屬的敘述）。

**$ab(5,10)=7$。** 下界：$N=30240>\overline M(5)=16970$ 排除 5 手；0A2B 類（7800 個候選）5 手內解不完，排除 6 手。certificate 沒有任何 D 行：36 個第二手軌道中 19 個由大小排除、1 個不分割，其餘 16 個的見證 cell 的每一個第三手都產生一個超過 exact $m_3$ 的 cell（81,075 行 S）。`abpc` 6 秒；獨立檢查器 325 秒，結論 VERIFIED。上界：7 手樹（32,929 個節點），深度分布 1、4、24、826、6830、16044、6511。它由 19 個回應類各自「6 手內解完」的子樹合併而成。18 個類別都在 2 分鐘內找到；困難集中在 0A2B 類（7800 個候選）：小預算的第一輪搜尋對 28 個第二手候選全部放棄；加上 symbol 集合規則（§6）並放寬預算後，$g_2=16789$（留一個舊 symbol 在原位、引入四個新 symbol）在 77 秒內成功，其中光是它的 0A2B cell（1806 個候選）就用了 67 秒。另有一份公開的 7 手構造（§9）；本研究沒有使用它，也沒有複核它。

### 3.3 複核狀態

| $(5,c)$ | 下界：實作 | 下界：獨立檢查 | 上界：樹 | 上界：檢查 |
|---|---|---|---|---|
| 5 | `abgen`、`abpc` | 與文獻值一致 | `abpc value` | `verify_strategy.py` |
| 6 | `abgen`、`abpc` | — | `abpc value` | 同上 |
| 7 | `abgen`、`abpc` | — | `abpc value` | 同上 |
| 8 | `abpc` | `verify_refutation.py` VERIFIED | `abpc strategy` | 同上 |
| 9 | `solver2`、`abgen`、`abpc` | 第一階段 numpy 檢查器 VERIFIED | `strategy.c`；`abpc search` | 同上（兩棵樹） |
| 10 | `abpc` | `verify_refutation.py` VERIFIED | `abpc class`（分類別、有預算）＋`merge_trees.py` | 同上 |

`abgen.c` 是第一階段寫的另一支通用程式，用 S1、S2 與 capacity（R1），沒有 S3 與 cache，與 `abpc.c` 不共用搜尋程式碼；它對 $c=5,6,7$ 的輸出在 `out/abgen_crosscheck.log`。$c=5,6,7$ 的下界 certificate 是 `out/refutation_5_5_1A4B_k4.cert`、`out/refutation_5_6_0A4B_k4.cert`、`out/refutation_5_7_0A3B_k4.cert`（第一手的該回應類在 4 手內解不完），由 `verify_refutation.py`（第六個參數 `4`）檢查；兩支程式的結果與之一致。所有檢查器都是 Python，與 C 程式不共用程式碼，但都出自同一位作者，彼此不算獨立；這不是 formal proof。

## 4. Plateau 內的難度不對稱【觀察】

$c=8,9,10$ 的值都是 7，但三者的下界與上界難度差了兩個數量級，而且方向相反。

| $(5,c)$ | 被反證的類別 | 第二手層直接由大小排除 | 第三手：S 行 | 第三手：D 行（需 3 手 exhaustive） | 單核時間 | 7 手樹的搜尋 |
|---|---|---|---|---|---|---|
| $(5,8)$ | 0A3B，1920 | 1／33 | 21,876 | 44,377 | 566 s | 1.1 s（`strategy`，第一個成功即停） |
| $(5,9)$ | 0A3B，3840 | 4／35 | 70,375 | 24,936 | 177 s | 9.6 s（`search` 第 1 輪） |
| $(5,10)$ | 0A2B，7800 | 19／36 | 81,075 | 0 | 6 s | 18 個類別合計約 2 分鐘；0A2B 類先失敗 28 次，改用新規則後 77 s |

（行數是 certificate 中被反證區塊的 S 行與 D 行總數；$(5,8)$、$(5,10)$ 與獨立檢查器的統計一致，$(5,9)$ 與第一階段 `solver2` 的 certificate 一致。「由大小排除」不含不分割的 $g_2=g_1$ 那一個軌道。）

**解讀。** 值從 $k$ 跳到 $k+1$ 的那個 $c$，候選數才剛超過 $k$ 手的能力，反證的餘裕最薄：$(5,8)$ 的 0A3B 類有 1920 個候選，而 $M(4)=1306$，第二手幾乎都能把最大 cell 壓到 $M(4)$ 以下，必須一路查到第四、五手。往 plateau 右邊走，候選數膨脹得比 capacity 快，$(5,10)$ 的反證只剩下比大小。上界則相反：$(5,8)$ 的 7 手樹隨手可得；$(5,10)$ 的搜尋卡在 0A2B 類，最容易迷路的是「symbol 集合幾乎已知、排列卻幾乎自由」的 cell（G10 的現象：同一個 symbol 集合在 $k$ 手可解的集合裡至多出現 $\Pi_k$ 次，§6）。沒有這條規則時搜尋在這種 cell 上反覆放棄；加上之後，同一個 cell（$g_2=13267$ 的 0A1B cell，756 個候選）6 秒內解掉。

**對研究規劃的含意。** 要決定 $ab(p,c)$ 的整張表，計算量集中在兩種格子：每個 plateau 的第一格（下界難）與最後一格（上界難）。這也表示「先證單調性 $ab(p,c)\le ab(p,c+1)$」的價值有限：它能把 plateau 第一格的下界傳到右邊，但右邊本來就便宜。

## 5. 與 $p=2,3,4$ 的比較、規律與猜想

### 5.1 已知的值

| $p\backslash c$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | 8 |
| 3 |  | 4 | 4 | 4 | 5 | 5 | 6 | 6 | 6 | 7 | 7 | 7 |
| 4 |  |  | 5 | 5 | 5 | 6 | 6 | 6 | 7 | 7 | 8 | 8 |
| 5 |  |  |  | 6 | **6** | **6** | **7** | **7** | **7** | 7–8 |  |  |
| 6 |  |  |  |  | 7 | **7** | ≥7 |  |  |  |  |  |
| 7 |  |  |  |  |  | **8** |  |  |  |  |  |  |

粗體是這次算出的值。$p=2,3$ 的列來自封閉公式 $ab(2,c)=\lceil c/2\rceil+1$、$ab(3,c)=\lfloor c/3\rfloor+3$（$c\le7$）與 $\lfloor(c+1)/3\rfloor+3$（$c\ge8$）；$p=4$ 的列與 $ab(5,5)$、$ab(6,6)$ 來自同一篇論文的表（[Jäger & Peczarski 2015](https://doi.org/10.1016/j.dam.2014.10.032)）。`abpc` 重算了 $p=2,3,4$、$c\le10$ 的 24 格與 $ab(5,5)$、$ab(6,6)$，全部一致（`out/values_p2_p4.log`）。

把同一張表改用 $d=c-p$ 排列，看「超出 $p$ 的手數」$e(p,d)=ab(p,p+d)-p$：

| $p\backslash d$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|---|
| 2 | 0 | 1 | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 |
| 3 | 1 | 1 | 1 | 2 | 2 | 3 | 3 | 3 | 4 | 4 |
| 4 | 1 | 1 | 1 | 2 | 2 | 2 | 3 | 3 | 4 | 4 |
| 5 | 1 | 1 | 1 | 2 | 2 | 2 | 2–3 |  |  |  |
| 6 | 1 | 1 | ≥1 |  |  |  |  |  |  |  |
| 7 | 1 |  |  |  |  |  |  |  |  |  |

### 5.2 觀察到的規律【觀察，不是定理】

- **P1（前五欄與 $p$ 無關）。** $d=1,2$ 時 $e=1$，$d=3,4$ 時 $e=2$，對 $p=2,3,4,5$ 全部成立（16 格）；$d=0$ 時 $e=1$ 對 $p=3,\dots,7$ 成立。也就是 $ab(p,p)=ab(p,p+1)=ab(p,p+2)=p+1$、$ab(p,p+3)=ab(p,p+4)=p+2$。
- **P2（小 $c$ 公式）。** $ab(p,c)=p+1+\lfloor(c-p)/3\rfloor$ 對 $p=3,4,5$、$p\le c\le2p$ 的 15 格全部成立，並延伸到 $(3,7)$、$(4,9)$、$(4,10)$、$(4,11)$、$(6,6)$、$(6,7)$、$(7,7)$。它**不是**一般定理：$(3,8)$ 的值是 6（公式給 5），$(4,12)$ 的值是 8（公式給 7），$p=2$ 整列都不符合。
- **P3（對 $p$ 單調）。** 固定 $d$、$p\ge3$ 時，已知的 $e(p,d)$ 隨 $p$ 不增。$p=2\to3$ 在 $d=0$ 是反例，所以這也只是 $p\ge3$ 的經驗規律。
- **P4（對 $c$ 單調）。** 已知的 $ab(p,c)$ 全部隨 $c$ 不減。
- **P5（兩個區域）。** $p=2,3$ 的公式在大 $c$ 時斜率是 $1/p$，與空回應的對手論證（G12）給的下界斜率一致。$p=4$ 在 $c=4,\dots,13$ 的平均斜率是 $1/3$，比 $1/4$ 陡；$p=5$ 在 $c=5,\dots,10$ 目前只看到 $1/3$ 的階梯。小 $c$ 區域的值由 capacity 決定（回應數隨 $c$ 增加到 $c=2p$ 為止，G1、G13），不是由 $c/p$ 決定。
- **P6（難度不對稱）。** §4。

### 5.3 猜想

- **C1（$d\le4$ 的值）。** 對所有 $p\ge3$：$ab(p,p+d)=p+1$（$d=0,1,2$），$=p+2$（$d=3,4$）。證據：$p=3,4,5$ 全部，$p=6$ 的 $d=0,1$，$p=7$ 的 $d=0$。這個猜想對大 $p$ 很可能是錯的：$ab(p,p)$ 是只有黑釘資訊的排列賽局，這次沒有查到它的漸近階是否為 $p+O(1)$。把它當成「小 $p$ 的規律、可被 $(6,8)$、$(6,9)$、$(7,8)$、$(8,8)$ 檢驗的預測」比較恰當。
- **C2（小 $c$ 公式的適用範圍）。** $p\ge3$、$p\le c\le2p$ 時 $ab(p,c)=p+1+\lfloor(c-p)/3\rfloor$。在 $p=5$ 的下一個檢驗點是 $(5,11)$：公式（延伸到 $2p+1$）預測 8，P3 給出 $e(5,6)\le e(4,6)=3$ 即同樣的上限 8。這次只得到 $7\le ab(5,11)\le8$（§6），兩種可能都還在。
- **C3（單調性）。** $ab(p,c)\le ab(p,c+1)$。這次查到的文獻中只有帶 dummy symbol 的變體 $ab_*$ 的單調性；capacity 的單調性（G9）是它的弱形式，已證。
- **C4（飽和門檻是緊的）。** $c<kp$ 時 $M(k;p,c)<M_\infty(k;p)$。證據見 G13 之後的數值。

### 5.4 沒有成立的想法【負面結果】

- 「$ab(p,c)$ 只依賴 $c/p$」：$p=4$ 的列在 $c=10,\dots,13$ 每 2 個 $c$ 就加 1，與 $c/p$ 的斜率不合。
- 「候選數夠大就能直接比 capacity」：只在 $(5,6)$ 與 $(5,10)$ 成立；$(5,8)$、$(5,9)$ 的反證分別有 44,377 與 24,936 個第三手需要真正的搜尋。
- 「pair capacity（把兩手歷史一起算）能取代搜尋」：對 $(5,9)$ 最後的 1,164 個葉，排除數是 0（第一版報告 §5.4）。

## 6. 哪些 $c$ 能 exact solve，哪些只能給上下界

**目前方法的成本結構。** 下界要反證「某個回應類在 $D-1$ 手內可解」。深度 $K=D-1$ 的反證，每多一層就多乘上一個「需要真正搜尋的 guess 數」；$m_2,m_3,M(4)$ 是 exact 的，所以最後 3、4 手的剪枝很銳利，再往上只有鬆的 $\overline M(k)$。

| $(5,c)$ | 值 | 下界需要的反證深度 $K$ | 反證是否需要 3 手以上的搜尋 | 狀態 |
|---|---|---|---|---|
| 5 | 6 | 4 | 需要，瞬間 | exact |
| 6 | 6 | —（純計數） | 否 | exact |
| 7 | 6 | 4 | 需要，瞬間 | exact |
| 8 | 7 | 5 | 需要，566 s | exact |
| 9 | 7 | 5 | 需要，177 s | exact |
| 10 | 7 | 5 | 否（6 s） | exact |
| 11 | 7 或 8 | 若值為 8 則 $K=6$ | 未做 | $7\le ab(5,11)\le8$ |
| $\ge12$ | 未知 | $K\ge6$ | 未做 | 只有 capacity 下界 |

**$c=11$。** 下界 7：$N=55440>\overline M(5)=21900$ 排除 5 手；0A2B 類（15,600 個候選）5 手內解不完，而且完全不需要搜尋：每一個第二手都在這個類別裡留下一個超過 $M(4)=2472$ 的 cell（最小的「最大 cell」是 3987，出現在 $g_2=26478$），唯一的例外 $g_2=g_1$ 不分割。這句話另外用一段不使用對稱性的 numpy 程式對全部 55,440 個第二手直接驗算過（`out/check_5_11_second_guess.log`）；$M(4)=2472$ 本身只有 `abpc` 一個實作。上界 8：`abpc search` 找到一棵 8 手樹（60,751 個節點，165 秒），檢查器確認最壞 8 手，其中 1,782 個 secret 落在第 8 手。所以 $7\le ab(5,11)\le8$。一次限時的 7 手嘗試（0A2B 類、6 手、每個 cell 120 秒預算，約 8 分鐘）在第一個第二手候選的 0A1B cell（2052 個候選）上放棄，沒有找到子樹，也不構成反證。

**為什麼 $c=11$ 是目前的邊界。** 若 $ab(5,11)=8$（C2 的預測），要反證的是「0A2B 類的 15,600 個候選 6 手內可解」。這比 $(5,8)$ 的反證多一層，而 $(5,8)$ 已經是 plateau 的第一格、最難的那種；$N$ 又大 8 倍。以 $(5,8)$ 的數字粗估：它在第三手層有 44,377 個需要搜尋的節點；多一層代表對其中每一個再展開數百到數千個第四手。沒有新的剪枝，這在單機上不可行。

**要把邊界往右推，缺的是什麼。**

1. **exact 的 $m_4(r)$（或夠緊的上界）。** $(5,10)$ 的反證之所以只花 6 秒，是因為 $m_3$ 是 exact 的。有了 $m_4$，$(5,11)$ 的 $K=6$ 反證會退化成 $(5,10)$ 那種比大小。照 G6 直接算 $m_4$，要對每個第二手的每個 cell 做一次完整的 3 手 capacity 最大化，這次沒有嘗試；它需要新的想法（例如下一點）。
2. **symbol 集合分解。** 由 G10 與 G0(a)：$k$ 手可解的集合裡，每個 symbol 集合至多出現 $\Pi_k$ 次，$\Pi_k$ 是「symbol 集合已知」這個子賽局的 capacity。對 $p=5$ 這次算出 $\Pi_2=5$、$\Pi_3=19$、$\Pi_4=60$（`src/perm_cap.c`，exhaustive；【專屬 $p=5$】）。這條規則比 $m_k(r)$ 便宜得多，而且正好針對 §4 說的那種 cell。它目前只用在找上界的 `search` 模式；要用在反證裡，需要先替 $\Pi_3,\Pi_4$ 的計算做獨立複核。
3. **空回應遞迴（G12）。** $c\ge10$ 之後，0A0B 類非空，可以走 $ab(5,c)\ge1+ab_*(5,c-5)$。這需要 $ab_*(5,c')$（帶 dummy symbol 的變體）在 $c'=5,6,\dots$ 的值；`abpc.c` 目前沒有實作 $ab_*$，這是把結果延伸到 $c\ge11$ 最直接的下一步。

**上界方面**，§4 的觀察是 plateau 的最後一格最難。$(5,10)$ 就是例子：它的 7 手樹不是「第一個成功即停」的搜尋找得到的（同一支程式的 exhaustive 模式跑了 13 分鐘沒有結果），需要加上 symbol 集合規則、依類別分開、並且對第二手多試幾種形狀。對 $c\ge11$，同樣的作法給得出「值加 1」的上界（例如 $(5,11)$ 的 8 手樹只花 165 秒），但要把上界壓到與下界相等，預期會遇到和 $(5,10)$ 的 0A2B 類一樣的困難。

## 7. Exact-search 演算法規格（一般 $AB(p,c)$，實作：`src/abpc.c`）

編譯時給定 $p,c$：`gcc -O2 -march=native -DP=5 -DC=9 -o abpc_5_9 abpc.c`。同一份原始碼跑了本報告所有的 $(p,c)$。

```
前處理
  X ← p 個相異 symbol 的碼，字典序；F[g][s] ← f(g,s)，N×N 個位元組
  Stab(g1) ← {(π,τ)}：π∈S_p 同時置換位置與 symbol 1..p，τ 置換未用 symbol
              （c−p>6 時只取前 6 個未用 symbol 的置換，是 Stab(g1) 的子群）
  第二手軌道代表 ← X / Stab(g1)
  m2(r) ← max_g |f(g, C(g1,r))|                       （exact）
  m3(r) ← max_{g∈第二手代表} Σ_{r'} cap_2(C(g1,r)∩C(g,r'))   （exact，G6）
  M(3)=1+Σ m2(r)，M(4)=1+Σ m3(r)                       （exact）
  M̄(k)=1+Σ_r min(|C(g1,r)|, M̄(k−1))，k≥5              （上界，G8）

solve(S, k)                      回傳一棵 k 手內解完 S 的子樹，或 FAIL
  |S|=1 → 直接猜；k≤1 → FAIL
  |S|≤|R| 且存在 g 使 f(g,·) 在 S 上單射 → 回傳（2 手）；否則若 k=2 → FAIL
  |S|>M̄(k) → FAIL                                      （R1）
  k=3：查 exact-key cache
  候選 g：全部 X；在第三手層只取 Stab(g1,g2) 的軌道代表   （S3）
    某個 cell 的大小 > 該回應的 capacity m_{k−1}(r) → 丟棄，記 S 行   （R1）
    S 整個落在同一個非 win cell → 丟棄，記 N 行                    （R3）
  其餘候選依 (最大 cell, Σ|cell|²) 排序後逐一嘗試；
    每個候選的 cell 依「大小 / capacity」由緊到鬆遞迴 solve(cell, k−1)，
    第一個 FAIL 的 cell 就否決這個候選（在第三手層記 D 行）
  全部候選被否決 → FAIL；k=3 的結果連同見證 guess 存入 cache

solve_class(r, K)                判定 Solv_K(C(g1,r))
  對每個第二手軌道代表 g2（依最大 cell 排序）                       （S2）
    有 cell 超過 capacity → [S]；不分割 → [N]；
    否則依緊度對 cell 呼叫 solve(cell, K−1)，第一個 FAIL 的 cell 即為見證 cell

value                            D=1,2,…：先比 N 與 M̄(D)，再依大小對各回應類呼叫 solve_class(r, D−1)（S1）
search D B4 B5 rounds            找上界用：與上面相同，但每個 4 手／5 手節點有工作量預算，
                                 超過就放棄該分支，預算每輪 ×4。放棄不是反證。
```

**每條規則為什麼 sound**

| 規則 | 內容 | 依據 |
|---|---|---|
| S1 | 第一手固定為 $(1,\dots,p)$ | G3 |
| S2 | 第二手只取 $\mathrm{Stab}(g_1)$ 軌道代表 | G5，$H=\mathrm{Stab}(g_1)$ |
| S3 | 第三手只取 $\mathrm{Stab}(g_1,g_2)$ 軌道代表 | G5；軌道由程式對每個 $g_2$ 重新列舉 |
| 子群截斷 | $c-p>6$ 時只用部分未用 symbol 的置換 | 子群的軌道是原軌道的細分，代表集合只會變大 |
| R1 | cell 大小超過 $m_{k-1}(r)$ 或 $\overline M(k)$ 就剪掉 | G6–G8；$m_2,m_3,M(4)$ 是 exact，$\overline M(k)$ 是其遞迴上界 |
| R3 | 跳過不分割的 guess | G11 |
| 分離捷徑 | $\lvert S\rvert\le\lvert R\rvert$ 時先試 2 手 | 找到即 $\mathrm{Solv}_2$，由 G0(b) 對更大的 $k$ 也成立；找不到時只在 $k=2$ 回 FAIL |
| cache | 以完整集合為 key，逐元素比對 | 相同集合、相同 $k$，答案相同；沒有 hash 碰撞風險 |
| 排序、緊度 | 只改變嘗試順序 | exhaustive 模式下所有候選都會被試到 |
| 時限 | 超時回報 `TIMEOUT (inconclusive)` | 與 `REFUTED (exhaustive)` 是不同的輸出，不會混用 |

`search` 模式不 sound（它會放棄分支），所以只拿來找策略樹；樹本身再由獨立的 `verify_strategy.py` 對全部 secret 模擬。本報告沒有任何下界依賴 `search` 的輸出。

**與第一版 $(5,9)$ 專用程式的差別。** `abpc.c` 多了三件事：(i) 2 手與 3 手 state 的 exact-key cache；(ii) cell 依「大小／capacity」排序，讓最可能失敗的 cell 先失敗；(iii) certificate 裡多一種 N 行。第一版的通用程式 `abgen.c`（有 S1、S2 與 capacity，沒有 S3 與 cache）在 $(5,8)$ 的 $D=6$ 上跑了十多分鐘沒有結束；`abpc.c` 用 566 秒完成同一個反證。這三項都只影響速度，不改變 soundness 的論證。

## 8. Lower-bound certificate

**格式【一般】**（例：`out/refutation_5_8_0A3B_k5.merged.cert`）

```
# AB(5,8) refutation log: class 0A3B of the first guess, 5 guesses left. ...
G2 21467 |Stab|=2 reps3=3480 BUCKET 0A3B SIZE 462      ← 第二手代表、見證 cell 與大小
  12345 0A3B S                                         ← 第三手、其壞 cell、理由
  ...
  58124 1A3B D
  ...
END 21467 0A3B REFUTED
```

理由欄：`S` = 該 cell 超過 exact capacity $m_3(r_3)$；`N` = 這一手不分割見證 cell；`D` = 該 cell 經 exhaustive search 確認 3 手內解不完。

**檢查器 `src/verify_refutation.py`（numpy，與 C 程式不共用程式碼）** 重新產生 $X$ 與 $F$、重新列舉群元素與第二手軌道、重新計算 $m_2,m_3,M(4)$，然後對每個第二手軌道確認三者之一：有 cell 超過 $M(4)$ 型的 capacity、不分割、或 log 裡有對應區塊。對每個區塊，它重新算出見證 cell、重新列舉 $\mathrm{Stab}(g_1,g_2)$ 的第三手軌道並確認每個軌道都有一行，再逐行檢查：S 行比大小，N 行比 cell，D 行由它自己做一次 3 手的 exhaustive search。檢查器不信任 log 裡的任何數字，只把 log 當成「該看哪個 cell」的提示。

**走向 Lean／小型 verifier。** 一般引理 G1、G2、G6–G11、G13 都是有限組合敘述，適合先形式化；各 $(p,c)$ 的實例則是「可判定命題＋提示」，可交給一個經過驗證的檢查器。目前最貴的是 D 行（$(5,8)$ 有 44,377 行，每行是一次 3 手 exhaustive search）；把 D 行再展開成「每個第四手的壞 cell」會讓 certificate 變大，但檢查器只剩 2 手的分離測試。$(5,10)$ 的 certificate 完全沒有 D 行，是最適合拿來做第一個形式化實例的。

## 9. 文獻定位

**$p\le4$ 已有精確值，$p=5$ 只有對角線一格。** $ab(2,c)$ 與 $ab(3,c)$ 有封閉公式，$ab(4,c)$ 在 $c\le13$ 有精確值、$c\ge14$ 上下界差 1；同一篇論文給出 $ab(p,p)$ 到 $p=6$（含 $ab(5,5)=6$），並把 5 pegs 列為未來工作（[Jäger & Peczarski 2015](https://doi.org/10.1016/j.dam.2014.10.032)）。$ab(4,10)=7$ 更早由 KWB 找上界、PPBB 證下界得到（[Chen et al. 2007](https://doi.org/10.1016/j.ejor.2006.08.058) (not read in full)）。5×10 找到一個 2026 年公開的構造性 7 手上界（GitHub: [Weijie608/Bulls-and-Cows-5-Digit-Solver](https://github.com/Weijie608/Bulls-and-Cows-5-Digit-Solver)），作者明言沒有下界；更早有一則 2013 年的新聞群組貼文宣稱 5×10 可在 7 手內解完，沒有附策略也沒有下界。完整的文獻對照與書目在 `docs/literature.md` 與 `docs/references.bib`。從 Jäger–Peczarski 2015 出發的前向引用（OpenAlex 列出 12 篇）裡沒有 $p=5$ 的精確值。所以就這次查到的範圍，$ab(5,6),\dots,ab(5,10)$ 都沒有已發表的值。

**下界方法有三種血統。** PPBB 是以 pigeonhole 剪枝的 backtracking（[Chen et al. 2007](https://doi.org/10.1016/j.ejor.2006.08.058) (not read in full)）。Jäger 與 Peczarski 不直接搜大 $c$：他們用空回應的對手論證把任意 $c$ 化約到小 $c$（G12），再以 reduction rule 消去同構 state 交給搜尋（[Jäger & Peczarski 2015](https://doi.org/10.1016/j.dam.2014.10.032)）。Tanaka 做期望值最佳化的完全搜尋，他的下界表以 $n\le14$、$\le127$、$\le864$ 分段，這三個門檻正是 $(4,10)$ 的 $M(2),M(3),M(4)$（[Tanaka 1996](https://doi.org/10.48550/arXiv.2207.04845)）；本報告的 G6–G8 把這個想法寫成一般的 capacity 遞迴，並指出它等價於值本身（G8）。

**對稱性。** Tanaka 用三類置換把 4×10 的第二手降到 19 種（[Tanaka 1996](https://doi.org/10.48550/arXiv.2207.04845)）；Ville 對可重複顏色的 Mastermind 用 free color／zero color 簽名合併等價 guess（[Ville 2013](https://doi.org/10.48550/arXiv.1305.1010)）；Klimoš 與 Kučera 把一般 deductive game 寫成邏輯公式、以圖同構合併等價實驗，但下界只用 $\lceil\log_{\mathrm{Out}}\lvert\mathrm{Val}\rvert\rceil$（[Klimoš & Kučera 2014](https://doi.org/10.48550/arXiv.1407.3926)）。本報告只用 stabilizer 軌道（S1–S3）加 exact capacity。

**不在範圍內、也不能直接搬用的結果。** 可重複顏色的 Generalized Mastermind（[Jäger & Peczarski 2009](https://doi.org/10.1016/j.ipl.2009.02.016) (not read in full)）碼空間、guess 與回應集合都不同；只有黑釘的 AB 變體回應更少（[El Ouali et al. 2018](https://doi.org/10.3390/g9010002) (not read in full)）；3×n 的 structural reduction 處理的是 $n\to\infty$ 的公式（[Huang & Lin 2010](https://doi.org/10.1007/978-3-642-12993-3_16) (not read in full)）。依照這一階段的範圍設定，這些變體都不展開。

**第二階段（average-case）的起點。** 4×10 的期望值最佳策略已由完全搜尋得到（[Tanaka 1996](https://doi.org/10.48550/arXiv.2207.04845)）；另有一份 2026 年的 preprint 討論 4 位數、限制 consistent guess 的平均手數（[Kim 2026](https://doi.org/10.5281/zenodo.24541919) (not read in full)）。$p=5$ 的 average-case 最佳值這次沒有查到。

Coverage: 上述論文是透過擷取工具對全文所做的自動摘要讀到的，不是原文本身；標了 (not read in full) 的只讀到摘要或搜尋片段，引用其中的確切數字前請對照原文。前向引用只查了 OpenAlex 對 Jäger–Peczarski 2015 列出的 12 篇，沒有對 preprint server 做系統性搜尋，所以「尚無已發表值」只代表這次搜尋沒找到。

## 10. 已證明、已計算、觀察、猜想：分類清單

**已證明的一般引理（紙筆證明，對所有 $p\le c$）**：G0（值與單調性）、G1（可達回應）、G2（類別大小）、G3（第一手 WLOG）、G4（第二手軌道數）、G5（state stabilizer）、G6（capacity 遞迴）、G7（capacity 剪枝，含多歷史版本）、G8（值＝capacity 飽和）、G9（capacity 對 $c$ 單調且有界）、G10（symbol 集合已知時至多 $p$ 種回應）、G11（不分割的 guess 不需要）、G13（capacity 在 $c=kp$ 飽和，本研究新增）。G12 引自文獻。這些都還沒有形式化。

**專屬特定 $(p,c)$ 的計算結果（電腦輔助，不可當一般定理引用）**

- $ab(5,5)=ab(5,6)=ab(5,7)=6$，$ab(5,8)=ab(5,9)=7$，$ab(5,10)=7$。
- §3.1 的 capacity 表；`capacity_p5.csv` 的 $m_2,m_3$。
- $\Pi_2=5$、$\Pi_3=19$、$\Pi_4=60$（$p=5$、symbol 集合已知的子賽局；單一實作）。
- $ab(6,7)=7$、$ab(7,7)=8$（`abpc` 與 `abgen` 兩支程式一致，樹經檢查；沒有 certificate）；$ab(6,8)\ge7$（`abpc`；0A4B 類 5 手內解不完）。7 手樹的限時搜尋（約 8 分鐘）在 0A4B 類的前幾個第二手候選上都放棄，上界未定。
- $7\le ab(5,11)\le8$（下界：單一實作加一項獨立驗算；上界：樹經檢查）。
- 第一階段報告中的 Theorem A、B、C、Proposition 4.4、Lemma 5.1、5.2：前四個是 $(5,9)$ 專屬；Lemma 5.1（多歷史 capacity）與 5.2（symbol 集合）已在本報告改寫成一般形式 G7、G10。

**實驗觀察**：§4 的難度不對稱；§5.2 的 P1–P6；§5.4 的負面結果；反證中見證 cell 幾乎都是 $g_2$ 的最大 cell（$(5,8)$ 的 31 個全部是 0A3B cell）。

**猜想**：§5.3 的 C1–C4。

## 11. 重現方式與檔案

```bash
cd ab5/src
for c in 5 6 7 8 9 10; do gcc -O2 -march=native -DP=5 -DC=$c -o abpc_5_$c abpc.c; done

./abpc_5_7 value 600 ../out/strategy_5_7.txt          # 值與策略樹（c=5,6,7 都在 1 秒內）
python3 verify_strategy.py 5 7 ../out/strategy_5_7.txt

./abpc_5_8 class 0 3 5 0 0 3000 0 99 ../out/refutation_5_8_0A3B_k5.cert    # 下界，約 10 分鐘
python3 -u verify_refutation.py 5 8 ../out/refutation_5_8_0A3B_k5.cert 0 3   # 獨立檢查，約 11 分鐘
./abpc_5_8 strategy 7 0 0 600 ../out/strategy_5_8.txt && python3 verify_strategy.py 5 8 ../out/strategy_5_8.txt

./abpc_5_9 class 0 3 5 0 0 3000 0 99 ../out/refutation_5_9_0A3B_k5.cert    # 約 3 分鐘
./abpc_5_9 search 7 1000 20000 4 1500 ../out/strategy_5_9.txt

./abpc_5_10 class 0 2 5 0 0 3000 0 99 ../out/refutation_5_10_0A2B_k5.cert  # 6 秒；需要約 1 GB 記憶體
python3 -u verify_refutation.py 5 10 ../out/refutation_5_10_0A2B_k5.cert 0 2 # 約 6 分鐘
```

$(5,10)$ 的上界分類別搜尋後合併（0A2B 類需要指定第二手的範圍；`R4=1` 啟用 symbol 集合規則）：

```bash
gcc -O2 -march=native -DP=5 -DC=10 -o abpc_5_10s abpc.c
./run_classes.sh 5 10 6 B "0 3 0" "1 1 0" "0 4 0" "1 3 0" "2 0 0" "3 0 0" "3 1 0" "0 5 0" "2 3 0"
./run_classes.sh 5 10 6 D "1 2 0" "0 1 0" "2 1 0" "1 0 0" "2 2 0" "0 0 0" "1 4 0" "4 0 0" "3 2 0"
R4=1 BUD4=20000 BUD5=240000 ROUNDS=1 ./abpc_5_10s class 0 2 6 0 0 8000 15 16 - ../out/t510/tree_0A2B.txt
python3 merge_trees.py 5 10 ../out/strategy_5_10.txt ../out/t510/tree_?A?B.txt
python3 verify_strategy.py 5 10 ../out/strategy_5_10.txt
```

這個搜尋是啟發式的，而且預算的定義在開發過程中改過（先是工作量單位，後來改成 CPU 時間），所以重跑不保證得到同一棵樹；交付的樹以 `verify_strategy.py` 的檢查為準。`out/regression_final_source.log` 記錄了最終版原始碼在預設（exhaustive）模式下重現 $(3,8)$、$(4,10)$、$(5,7)$ 的值，以及與交付檔逐位元相同的 $(5,10)$ certificate。

| 檔案 | 內容 |
|---|---|
| `AB5_report.md` | 本報告 |
| `src/abpc.c` | 通用 solver（§7） |
| `src/verify_strategy.py` | 策略樹檢查器（純 Python） |
| `src/verify_refutation.py` | 反證 log 檢查器（numpy） |
| `src/perm_cap.c` | $\Pi_k$ 的計算 |
| `src/run_classes.sh`、`src/merge_trees.py` | 分類別搜尋上界並合併成一棵樹 |
| `out/values_p5.log`、`values_p2_p4.log`、`values_p6.log`、`values_p7.log` | 各 $(p,c)$ 的值與 capacity |
| `out/capacity_p5.csv` | $p=5$、$c=5,\dots,11$ 各回應類的大小、$m_2$、$m_3$ |
| `out/refutation_5_8_0A3B_k5.merged.cert`、`refutation_5_9_0A3B_k5.cert`、`refutation_5_10_0A2B_k5.cert` | 下界 certificate |
| `out/verify_refutation_5_8_0A3B.log`、`verify_refutation_5_10_0A2B.log` | 獨立檢查器的輸出 |
| `out/strategy_5_5.txt` … `strategy_5_11.txt`、`strategy_6_6.txt`、`strategy_6_7.txt`、`strategy_7_7.txt` | 策略樹（每行：節點編號、深度、guess、子節點數、回應:子節點） |
| `out/t510/` | $(5,10)$ 各回應類的子樹與搜尋 log（含 0A2B 類失敗的第一輪） |
| `out/abgen_crosscheck.log` | 第一階段通用程式對 $(5,5),(5,6),(5,7),(6,6),(6,7),(7,7)$ 的輸出 |
| `out/class_5_11_0A2B_k5.log`、`check_5_11_second_guess.log` | $(5,11)$ 的下界與獨立驗算 |
| `out/perm_cap.log`、`regression_final_source.log` | $\Pi_k$ 的輸出；最終版原始碼的回歸測試 |

第一階段 $(5,9)$ 專用的程式與報告仍在 `ab59/`。

## 12. 限制與下一步

**限制**

- 所有精確值都是電腦輔助的結果。下界依賴 exhaustive search 的程式正確性；$c=5,\dots,10$ 有獨立檢查器（$c=5,6,7$ 的 certificate 尚未由另一套工具檢查），$p=6,7$ 依賴兩支程式一致，$(5,11)$ 的下界只有單一實作加一項驗算。沒有任何一項經過 Lean 或其他 proof assistant 驗證。
- 所有計算都在 2 核、約 8 GB 的容器上完成；$(5,8)$ 的反證時間、$(5,11)$ 是否可行等判斷都以這個規模為準。
- 策略樹只保證最壞情況的手數，沒有對平均手數做最佳化；表中的平均值只是這些樹的平均，不是 average-case 的最佳值。
- 文獻搜尋的範圍見 §9 的 Coverage。

**下一步（依優先序）**

1. 決定 $ab(5,11)$ 是 7 還是 8。兩個方向都值得試：找 7 手樹（困難點預期在 0A2B 類的 15,600 個候選），或做 $K=6$ 的反證（需要下面第 2 點的新剪枝）。
2. 實作 $ab_*$（帶 dummy symbol）以使用 G12，並把 symbol 集合規則（$\Pi_k$）做獨立複核後納入反證，目標是 $(5,11)$ 的下界。
3. 把 $(5,10)$ 的 certificate（沒有 D 行）連同 G1、G2、G6、G11 做成第一個 Lean 實例。
4. 檢驗 C1、C2：$(6,8)$ 的上界、$(6,9)$、$(7,8)$、$(8,8)$。
5. 第二階段：$p=5$ 的 average-case。現有的策略樹（只為最壞情況而找）給出平均手數的上界：$c=5,\dots,10$ 依序是 4.517、4.861、4.977、5.234、5.522、5.932，$(5,11)$ 的 8 手樹是 6.230。最佳值需要另一套以期望值為目標的搜尋。
