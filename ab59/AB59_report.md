# AB(5,9) 的 exact worst-case query complexity

**結論：AB(5,9) = 7。** 下界 7 是 computer-assisted proof（exhaustive search，pruning 全部有 soundness 論證，並由獨立實作複核）；上界 7 是一棵明確的策略樹，已對 15120 個 secret 逐一重放驗證。

本文每個敘述都標上狀態：

- 【證明】本文給出完整數學論證，不依賴電腦。
- 【計算】有限計算的結果；附可重跑的程式，且至少有一個獨立實作得到相同結果。
- 【觀察】實驗觀察，沒有被當成證明的一部分。
- 【猜想】尚未證明。

## 0. 結果一覽

| 編號 | 敘述 | 狀態 | 依據 |
|---|---|---|---|
| Lemma 2.1 | 可達 feedback 恰有 19 種（$1\le A+B\le 5$，去掉 4A1B） | 【證明】＋【計算】 | §2 |
| Lemma 3.2 | 第一手可取 12345（WLOG） | 【證明】 | §3 |
| Lemma 3.3 | 第二手在 $\mathrm{Stab}(12345)$ 下恰有 35 個軌道 | 【證明】＋【計算】 | §3 |
| Lemma 4.2 | capacity 遞迴式 $\mathrm{cap}_{k+1}(T)=\max_g\big([g\in T]+\sum_r \mathrm{cap}_k(T\cap C(g,r))\big)$ | 【證明】 | §4 |
| Prop. 4.4 | $M(2)=19,\ M(3)=218,\ M(4)=1853$（naive 計數給 19、343、6175） | 【計算】 | `capacity.c`、`verify_refutation.py` |
| Theorem A | $AB(5,9)\ge 6$（depth 5 不可能） | 【證明】＋18 個數的【計算】 | §4，`verify_depth5.py` |
| Theorem B | $C(12345,\text{0A3B})$（3840 個候選）無法在 5 手內解完，故 $AB(5,9)\ge 7$ | 【計算】（exhaustive，三套實作一致） | §5 |
| Theorem C | 存在最壞 7 手的策略，故 $AB(5,9)\le 7$ | 【計算】（明確的樹＋獨立 verifier） | §6 |
| Cor. | $AB(5,9)=7$ | 由 B、C | |

研究起點的數值全部重算成立：$|X|=15120$；0A3B 有 3840 個候選；該 state 的最佳第二手最大 bucket 恰為 852（唯一軌道，代表 21678）。

**十個研究問題的對應章節：** ①形式化 → §1；②可達 feedback → §2；③計數型 vs 結構型下界 → §4；④對稱與 canonical state → §3；⑤搜尋設計與各規則的 soundness → §7；⑥depth 5、depth 6 → §4.3、§5；⑦「若為 6」不成立，depth 5 的 certificate 見 §4.3；⑧為何 bucket size 不夠、更強的 lemma → §5.3–§5.4；⑨文獻 → §9；⑩狀態標記 → 全文與 §10。

## 1. 形式化

**碼與 feedback。** $\Sigma=\{1,\dots,9\}$，$X=\{x\in\Sigma^5:\ x_i\ne x_j\ (i\ne j)\}$，$|X|=9\cdot8\cdot7\cdot6\cdot5=15120$。secret 與 guess 都取自 $X$。

$$f(g,s)=(A,B),\qquad A=\#\{i:\ g_i=s_i\},\qquad B=\lvert \mathrm{set}(g)\cap\mathrm{set}(s)\rvert-A .$$

記 $R=f(X\times X)$、$\mathrm{win}=(5,0)$、$C(g,r)=\{s\in X: f(g,s)=r\}$。

**State。** 歷史 $h=((g_1,r_1),\dots,(g_t,r_t))$ 的 state 是相容集合 $S(h)=\bigcap_i C(g_i,r_i)$。之後的賽局只依賴 $S(h)$ 與剩餘手數，不依賴歷史的順序。

**Strategy 與目標。** strategy $\sigma$ 把每個尚未出現 win 的歷史映到下一手 $\sigma(h)\in X$（guess 不必與歷史相容）。$\mathrm{cost}_\sigma(s)$ 是對 secret $s$ 出現 win 時的手數（含猜中的那一手）。

$$AB(5,9)=\min_{\sigma}\ \max_{s\in X}\ \mathrm{cost}_\sigma(s).$$

**可解性述詞。** 對 $S\subseteq X$、$k\ge 0$：

$$\mathrm{Solv}_0(S)\iff S=\emptyset,\qquad \mathrm{Solv}_k(S)\iff \exists g\in X\ \ \forall r\in R\setminus\{\mathrm{win}\}:\ \mathrm{Solv}_{k-1}\big(S\cap C(g,r)\big).$$

特例：$\mathrm{Solv}_1(S)\iff |S|\le 1$；$\mathrm{Solv}_2(S)\iff$ 存在 $g$ 使 $f(g,\cdot)$ 在 $S$ 上為單射。

**Lemma 1.1【證明】** $AB(5,9)=\min\{k:\mathrm{Solv}_k(X)\}$。
*證明。* 把深度 $\le k$ 的 strategy tree 沿根的回應展開即得 $\mathrm{Solv}_k(X)$ 的見證；反之亦然。codemaker 是否 adaptive 不影響這個值，因為定義中對 $r$ 取的是全稱量詞。∎

- **Upper bound** $AB(5,9)\le k$：給出一棵深度 $\le k$ 的策略樹（certificate＝樹，verifier＝重放 15120 個 secret）。
- **Lower bound** $AB(5,9)\ge k+1$：證明 $\neg\mathrm{Solv}_k(X)$。這是對 $g$ 的全稱敘述，certificate 是一棵 refutation tree（§8）。

**Lemma 1.2（單調性）【證明】** (a) $S'\subseteq S$ 且 $\mathrm{Solv}_k(S)\Rightarrow \mathrm{Solv}_k(S')$。(b) $\mathrm{Solv}_k(S)\Rightarrow\mathrm{Solv}_{k+1}(S)$。
*證明。* 對 $k$ 歸納，使用同一個見證 $g$。∎

## 2. 可達的 feedback

**Lemma 2.1【證明】** $R=\{(A,B): A,B\ge0,\ 1\le A+B\le5\}\setminus\{(4,1)\}$，$|R|=19$。
*證明。* 兩個 5 元子集在 9 元集合中至少交 $5+5-9=1$ 個元素，故 $A+B\ge1$。若 $A=4$ 且五個 symbol 全相同，剩下那個 symbol 只能落在剩下那個位置，於是 $A=5$，故 $(4,1)$ 不可達。其餘 19 種由下表的正類別大小可知皆可達。∎

類別大小（對任何 $g$ 相同）：令 $k=A+B$，

$$|C(g,(A,B))|=\binom5k\binom4{5-k}\cdot\binom kA\sum_{j=0}^{k-A}(-1)^j\binom{k-A}{j}(5-A-j)! .$$

| | B=0 | B=1 | B=2 | B=3 | B=4 | B=5 |
|---|---|---|---|---|---|---|
| A=0 | – | 480 | 3120 | **3840** | 1060 | 44 |
| A=1 | 120 | 1440 | 2520 | 880 | 45 | |
| A=2 | 240 | 720 | 360 | 20 | | |
| A=3 | 120 | 80 | 10 | | | |
| A=4 | 20 | – | | | | |
| A=5 | 1 | | | | | |

【計算】`basic.c` 枚舉全部 $15120^2$ 個有序對，得到同一張表（總和 15120）。

## 3. 對稱性與 canonical state

**群作用。** $G=S_9\times S_5$ 作用在 $X$：$(\pi,\rho)\cdot x=(\pi(x_{\rho^{-1}(1)}),\dots,\pi(x_{\rho^{-1}(5)}))$（先換位置、再換 symbol）。$|G|=9!\cdot5!=43{,}545{,}600$。

**Lemma 3.1（不變性）【證明】** $f(\tau g,\tau s)=f(g,s)$，故 $\tau\,C(g,r)=C(\tau g,r)$，且 $\mathrm{Solv}_k(\tau S)\iff\mathrm{Solv}_k(S)$。
*證明。* $A$、$B$ 只依賴「同位置同 symbol」與「共有 symbol 數」，兩者在同時置換位置與 symbol 下不變；$\mathrm{Solv}$ 的部分對 $k$ 歸納，把見證 $g$ 換成 $\tau g$。∎

**Lemma 3.2（第一手 WLOG）【證明】** $G$ 在 $X$ 上遞移，且 $\tau X=X$。因此
$\mathrm{Solv}_k(X)\iff\forall r\ne\mathrm{win}:\ \mathrm{Solv}_{k-1}(C(12345,r))$。
*證明。* 若 $g$ 是 $\mathrm{Solv}_k(X)$ 的見證，取 $\tau$ 使 $\tau g=12345$；由 Lemma 3.1，$C(12345,r)=\tau C(g,r)$ 與 $C(g,r)$ 同為可解或同為不可解。∎

**Lemma 3.3（第二手軌道）【證明】＋【計算】** $H_1=\mathrm{Stab}_G(12345)\cong S_5\times S_4$，$|H_1|=2880$（$43{,}545{,}600/2880=15120$）。$X$ 在 $H_1$ 下恰有 35 個軌道。
*證明。* 第二手 $g_2$ 相對於 $g_1=12345$ 是一個 $[5]$ 上的 partial injection $\varphi$：若 $g_2$ 的第 $i$ 位是 symbol $j\le5$ 則 $\varphi(i)=j$，若是新 symbol（6–9，彼此可互換）則 $\varphi(i)$ 無定義。$H_1$ 的作用恰是 $S_5$ 共軛。共軛類由「cycle type $\lambda$＋path type $\mu$」決定，$|\lambda|+|\mu|=5$，而 path 的個數＝新 symbol 的個數 $\le4$。故軌道數 $=\sum_{j=0}^5p(j)p(5-j)-1=36-1=35$（扣掉 $\mu=1^5$）。∎
對一般 $(p,c)$，軌道數是 $\#\{(\lambda,\mu):|\lambda|+|\mu|=p,\ \ell(\mu)\le c-p\}$；$(4,10)$ 給 20，與 Tanaka 的「第二手 19 種」加上重複第一手相符。

**Lemma 3.4（state stabilizer pruning）【證明】** 設 state $S=\bigcap_{i\le t}C(g_i,r_i)$，$H=\bigcap_i\mathrm{Stab}_G(g_i)$。對 $\tau\in H$ 有 $\tau S=S$，且 $g$ 是 $\mathrm{Solv}_k(S)$ 的見證若且唯若 $\tau g$ 是。所以下一手只需取 $H$-軌道代表。
*證明。* $\tau C(g_i,r_i)=C(g_i,r_i)$ 故 $\tau S=S$；$\tau(S\cap C(g,r))=S\cap C(\tau g,r)$，再用 Lemma 3.1。∎

實作上用到 S1（第一手固定）、S2（第二手 35 軌道）、S3（第三手取 $\mathrm{Stab}(g_1,g_2)$ 的軌道代表，用到的 30 個第二手其 $\lvert\mathrm{Stab}(g_1,g_2)\rvert$ 從 2 到 144）。第四手以後 stabilizer 幾乎是平凡的，沒有使用。

**Canonical state / isomorphism class（設計說明）。**

- *歷史的同構：* 兩個歷史（視為 $(g_i,r_i)$ 的**集合**，順序無關）同構，若存在 $\tau\in G$ 把一個映到另一個。canonical form 可以用圖的 canonical labelling 得到：頂點＝5 個位置、9 個 symbol、每個 guess 一個（以回應著色）、每個 (guess, 位置) 一個格點，格點連到它的 guess、位置與 symbol。位置、symbol、guess 三類頂點各自可置換，正好對應 $G$ 與歷史順序。
- *state 的同構更粗：* 不同構的歷史可以給出同一個（或同構的）候選集合。memoization 應以候選集合本身的 canonical form 為 key；小集合（$\le 218$，搜尋量集中處）才划算。
- *便宜的特例：* 「從未被猜過的 symbol 可互換」與「已知不在 secret 中的 symbol 可互換」是 $H$ 的子群與 state 自同構的子群，Tanaka 與 Ville 的做法都屬於這一類（§9）。
- *還沒用到的對稱：* 若 $r_1=r_2$，交換 $g_1,g_2$ 的 $\tau$ 也固定 $S$，可再省約一半的第三手。

## 4. 下界 I：計數型與結構型

### 4.1 只看候選數的 bound

每一手最多 18 個非終止回應，所以 $k$ 手內最多處理 $1+18+\dots+18^{k-1}$ 個候選：1、19、343、6175、111151。由 $6175<15120\le111151$ 只能得到 $AB(5,9)\ge5$。這個 bound 完全不看賽局結構。

### 4.2 Capacity：把賽局結構放進 pigeonhole

**定義。** $\mathrm{cap}_k(T)=\max\{|S|: S\subseteq T,\ \mathrm{Solv}_k(S)\}$。$M(k)=\mathrm{cap}_k(X)$，$m_k(r)=\mathrm{cap}_k(C(12345,r))$。

**Lemma 4.2（capacity 遞迴）【證明】**

$$\mathrm{cap}_1(T)=\min(1,|T|),\qquad \mathrm{cap}_2(T)=\max_{g\in X}\lvert f(g,T)\rvert,\qquad \mathrm{cap}_{k+1}(T)=\max_{g\in X}\Big([g\in T]+\sum_{r\ne\mathrm{win}}\mathrm{cap}_k\big(T\cap C(g,r)\big)\Big).$$

*證明。* ($\le$) 若 $S\subseteq T$ 以第一手 $g$ 在 $k+1$ 手內可解，則每個 $S\cap C(g,r)$ 在 $k$ 手內可解，大小 $\le\mathrm{cap}_k(T\cap C(g,r))$；win 那一格最多貢獻 $g$ 自己。($\ge$) 在每個 cell 內取達到 $\mathrm{cap}_k$ 的子集，連同 $g$（若 $g\in T$）取聯集；先猜 $g$ 即可在 $k+1$ 手內解完。$k=2$ 的式子是 $\mathrm{Solv}_2$ 的改寫。∎

**Corollary 4.3（剪枝規則 R1）【證明】** 若 state $S$ 的歷史中含有 $(g,r)$，且 $\mathrm{Solv}_k(S)$，則 $|S|\le m_k(r)\le M(k)$。
*證明。* $S\subseteq C(g,r)$，用 Lemma 3.1 把 $g$ 搬到 12345。∎

**Proposition 4.4【計算】** （`capacity.c`；`verify_refutation.py` 以 numpy 獨立重算，數值相同）

| $r$ | 0A1B | 0A2B | 0A3B | 0A4B | 0A5B | 1A0B | 1A1B | 1A2B | 1A3B | 1A4B | 2A0B | 2A1B | 2A2B | 2A3B | 3A0B | 3A1B | 3A2B | 4A0B |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $\lvert C_r\rvert$ | 480 | 3120 | 3840 | 1060 | 44 | 120 | 1440 | 2520 | 880 | 45 | 240 | 720 | 360 | 20 | 120 | 80 | 10 | 20 |
| $m_2(r)$ | 10 | 17 | 19 | 14 | 5 | 9 | 17 | 19 | 14 | 5 | 15 | 18 | 14 | 4 | 15 | 11 | 4 | 7 |
| $m_3(r)$ | 72 | 187 | 218 | 146 | 19 | 48 | 180 | 214 | 142 | 18 | 115 | 181 | 125 | 13 | 83 | 62 | 9 | 20 |

$$M(2)=19,\qquad M(3)=1+\sum_r m_2(r)=218,\qquad M(4)=1+\sum_r m_3(r)=1853,\qquad M(5)\le 1+\sum_r\min(\lvert C_r\rvert,M(4))=11199 .$$

對照 naive 的 19、343、6175、111151：**第三手起 naive bound 就鬆了 1.6 倍，第四手鬆了 3.3 倍。** 鬆的來源是結構性的：例如 $A+B=5$ 的類別（0A5B、1A4B、2A3B、3A2B）symbol 集合已知，之後任何一手的 $A+B$ 被固定，最多只剩 5 種回應【證明：$A'+B'=\lvert\mathrm{set}(g')\cap U\rvert$ 為常數，$A'$ 至多取 5 個值】，所以 $m_2\le5$ 而不是 19。

*與文獻的對應【觀察】：* 同一支通用程式對 $(4,10)$ 算出 $M(2),M(3),M(4)=14,127,864$，正是 Tanaka (1996) 期望值下界表的三個分段門檻（§9）。

### 4.3 Depth 5 不可能

**Theorem A【證明，依賴 Prop. 4.4 中的 $m_2$】** $AB(5,9)\ge6$。
*證明。* 只用 $m_2$：$M(3)=218$，$M(4)\le1+\sum_r\min(\lvert C_r\rvert,218)=2640$。第一手 12345（Lemma 3.2）的 0A3B 類有 $3840>2640\ge M(4)$ 個候選，由 Cor. 4.3 它無法在 4 手內解完，故 $\neg\mathrm{Solv}_5(X)$。∎

同一個結論的三個獨立見證【計算】：(i) $15120>M(5)$（只用 $m_2$ 也有 $M(5)\le13440$）；(ii) $3840>M(4)=1853$；(iii) bucket 路線：0A3B 的每個第二手都留下 $\ge852>218=M(3)$ 的 bucket（0A2B、1A2B 類也分別有 $692$、$504>218$）。

`verify_depth5.py`（32 行、只用 numpy、20 秒）從定義重算 18 個 $m_2(r)$ 並完成 (i)(ii) 的檢查。這是最適合先 Lean 化的部分：整個證明只需要「對每個 $r$ 與每個 $g'$，$g'$ 在 $C(12345,r)$ 上的相異回應數 $\le m_2(r)$」這 $18\times15120$ 個有限事實。

## 5. 下界 II：depth 6 不可能

**Theorem B【計算】** $\neg\mathrm{Solv}_5\big(C(12345,\text{0A3B})\big)$。由 Lemma 3.2，$\neg\mathrm{Solv}_6(X)$，即 $AB(5,9)\ge7$。

### 5.1 Refutation 的結構

證明是一棵四層的 refutation tree，每一層都是「對所有 guess，存在一個壞回應」：

1. **第二手**：只需 35 個軌道代表（Lemma 3.3）。其中 5 個（12345、12354、12453、13452、13254）留下大於 $M(4)=1853$ 的 cell，由 Cor. 4.3 直接排除。
2. 其餘 30 個各取**最大的 cell** $B_2$（852 到 1740 個候選），要證 $\neg\mathrm{Solv}_4(B_2)$。
3. **第三手**：對 $\mathrm{Stab}(g_1,g_2)$ 的每個軌道代表 $g_3$（Lemma 3.4），指出一個 cell $B_3=B_2\cap C(g_3,r_3)$，它要嘛 $\lvert B_3\rvert>m_3(r_3)$，要嘛由下一層證明 $\neg\mathrm{Solv}_3(B_3)$。
4. **第四手**：對全部 15120 個 $g_4$，指出一個 cell 超過 $m_2(r_4)$；若所有 cell 都在 cap 之內，則指出一個 cell，對它窮舉 15120 個第五手都無法把元素兩兩分開（$\neg\mathrm{Solv}_2$）。

| 第二手 $g_2$ | $\lvert\mathrm{Stab}(g_1,g_2)\rvert$ | 見證 cell（大小） | 第三手軌道數 | 其中 size cap 排除 | 其中需第四手窮舉 | 通過所有 size cap 的 $(B_3,g_4)$ |
|---|---|---|---|---|---|---|
| 21678 | 12 | 0A2B（852） | 1381 | 918 | 463 | 0 |
| 21467 | 4 | 0A3B（854） | 4575 | 2478 | 2097 | 0 |
| 23167 | 12 | 0A3B（854） | 1519 | 819 | 700 | 0 |
| 23678 | 2 | 0A3B（854） | 7680 | 4422 | 3258 | 372 |
| 23467 | 2 | 0A3B（856） | 8820 | 4692 | 4128 | 14 |
| 26478 | 2 | 0A3B（856） | 7596 | 4458 | 3138 | 328 |
| 23657 | 2 | 0A3B（861） | 8820 | 4798 | 4022 | 0 |
| 21436 | 48 | 0A3B（888） | 575 | 384 | 191 | 24 |
| 23416 | 24 | 0A3B（888） | 1023 | 641 | 382 | 24 |
| 23156 | 18 | 0A3B（897） | 1370 | 854 | 516 | 96 |
| 21456 | 12 | 0A3B（900） | 2113 | 1361 | 752 | 72 |
| 23456 | 6 | 0A3B（900） | 4020 | 2511 | 1509 | 234 |
| 13657 | 4 | 0A3B（1014） | 4440 | 3827 | 613 | 0 |
| 13467 | 2 | 0A3B（1014） | 8820 | 7470 | 1350 | 0 |
| 13267 | 8 | 0A3B（1016） | 2337 | 1985 | 352 | 0 |
| 13678 | 2 | 0A3B（1018） | 7680 | 7090 | 590 | 0 |
| 13426 | 18 | 0A3B（1032） | 1370 | 1208 | 162 | 0 |
| 13256 | 12 | 0A3B（1044） | 2113 | 1868 | 245 | 0 |
| 13456 | 6 | 0A3B（1047） | 4020 | 3560 | 460 | 0 |
| 26789 | 6 | 0A3B（1158） | 2652 | 2652 | 0 | 0 |
| 12467 | 4 | 0A3B（1198） | 4575 | 4575 | 0 | 0 |
| 12436 | 24 | 0A3B（1206） | 1120 | 1116 | 4 | 0 |
| 12678 | 12 | 0A3B（1212） | 1381 | 1381 | 0 | 0 |
| 12456 | 12 | 0A3B（1227） | 2113 | 2109 | 4 | 0 |
| 12367 | 24 | 0A3B（1420） | 857 | 857 | 0 | 0 |
| 12356 | 36 | 0A3B（1443） | 788 | 788 | 0 | 0 |
| 16789 | 24 | 0A3B（1512） | 710 | 710 | 0 | 0 |
| 12346 | 144 | 0A3B（1668） | 243 | 243 | 0 | 0 |
| 21453 | 144 | 0A3B（1740） | 287 | 287 | 0 | 0 |
| 23451 | 120 | 0A3B（1740） | 313 | 313 | 0 | 0 |
| 13254 | 192 | 0A3B（2016）＞ $M(4)$ | – | – | – | – |
| 13452 | 96 | 0A3B（2016）＞ $M(4)$ | – | – | – | – |
| 12453 | 144 | 0A3B（2352）＞ $M(4)$ | – | – | – | – |
| 12354 | 288 | 0A3B（2760）＞ $M(4)$ | – | – | – | – |
| 12345 | 2880 | 0A3B（3840）＞ $M(4)$ | – | – | – | – |
| **合計（30 個）** | | | **95,311** | **70,375** | **24,936** | **1,164** |

第四手層共有 $24{,}936\times15120=377{,}032{,}320$ 個 $(B_3,g_4)$，其中 377,031,156 個被 $m_2$ 的 size cap 排除，只剩 **1,164** 個需要「兩兩可分」的檢查，而且全部失敗。單核 118 秒。

### 5.2 這個結果被檢查了幾次

| 實作 | 與其他實作共用的東西 | 結果 |
|---|---|---|
| `solver2.c`（C；R1 精確 capacity＋S1–S3） | – | REFUTED (exhaustive)，118 s |
| `verify_refutation.py`（numpy） | 只讀 `solver2` 的 log 當提示（每個 $g_2$、$g_3$ 的見證回應）；碼表、feedback、對稱群、$m_2,m_3,M(4)$、軌道覆蓋、每一行的不可解性全部自己重算 | VERIFIED，655 s |
| `abgen.c`（C；通用 $(p,c)$，只用 S1–S2，不用 S3） | 遞迴骨架與 `solver2` 相同，程式另寫 | D=6 impossible（class 0A3B，360 s）、D=7 possible，回報 $ab(5,9)=7$ |
| `solver.c`（C；naive cap 19/343/6175，只用 S1–S2） | – | 20 分鐘 CPU 內未跑完（已處理的 15 個第二手全部被反證，沒有反例），不計入證據 |

`abgen.c` 另外重現了所有查得到的已發表值【計算】：$ab(2,c)$（$c=2..10$）、$ab(3,c)$（$c=3..10$）、$ab(4,c)$（$c=4..10$，含 $ab(4,9)=6$、$ab(4,10)=7$）、$ab(5,5)=6$，與 Jäger–Peczarski 的 Table 1、Table 2 完全一致；$(4,10)$ 的 depth 6 是被第一手後最大的類 0A1B（1440 個候選）反證的；Chen 等人的下界引理用的也是這個 1440 類（據其會議版的搜尋片段）。

搜尋中沒有使用 hash、transposition table 或任何隨機化步驟，所以不存在 hash collision 類的 soundness 風險。信任基礎是 C 編譯器、numpy，以及 §3–§4 的幾個引理。

### 5.3 為什麼只靠 bucket size 證不了 depth 6

同一個 refutation，用三種「大小資訊」各能封閉多少：

| 層 | naive cap（19／343／6175） | 精確 response-specific cap（$m_2$／$m_3$／$M(4)$） |
|---|---|---|
| 第二手：被 size 直接排除的軌道 | 0／35（連 3840 都 $<6175$） | 5／35 |
| 第三手：通過 size 檢查、必須往下搜的比例 | 93.8%（227,029／241,920，前 16 個第二手的全部 guess） | 26.2%（24,936／95,311 個軌道代表） |
| 第四手：所有 cell 都在 cap 內的 $(B_3,g_4)$ | 454,352（前 16 個第二手中已檢查的 215,040 個 $B_3$） | 1,164（整個證明） |

【觀察】兩個結論：

1. **naive 的 bucket-size 論證在每一層都封不住。** 852 遠小於 6175；有九成以上的第三手把 852 切成全 $\le343$ 的 cell；還有幾十萬個第四手把 cell 切成全 $\le19$。純計數看來 depth 6「可行」。
2. **即使用精確 capacity，size 仍差最後一步。** 有 1,164 個第四手把 $B_3$ 切成每個 cell 都不超過 $m_2(r_4)$ 的樣子，size 上無懈可擊；它們失敗的原因是組合性的：某個 $\le19$ 元的 cell 不存在任何一手能給出兩兩相異的回應。這是 $\mathrm{Solv}_2$ 的定義本身，不是任何「單一類別的 capacity」能表達的。

所以 depth 6 的不可能性本質上是「capacity（Lemma 4.2）＋可分性（$\mathrm{Solv}_2$）」，而不是 pigeonhole on bucket sizes。

### 5.4 更強的 structural lemma

**Lemma 5.1（多重歷史 capacity）【證明】** 若 state $S$ 的歷史含 $(g_{i_1},r_{i_1}),\dots,(g_{i_t},r_{i_t})$，則
$\mathrm{Solv}_k(S)\Rightarrow\lvert S\rvert\le\mathrm{cap}_k\big(\bigcap_j C(g_{i_j},r_{i_j})\big)$；右邊只依賴 $(g_{i_1},\dots,g_{i_t})$ 的 $G$-軌道與回應。
*證明。* $S$ 是右邊集合的子集，用 $\mathrm{cap}$ 的定義與 Lemma 3.1。∎

這給出一個 bound 的階層：$t=1$ 是 R1（每個 $k$ 只有 18 個數）；$t=2$ 是 **pair capacity**（35 種相對型 $\times18\times18$ 個數，$k=2$ 時每個數是一次 $15120\times\lvert\text{cell}\rvert$ 的掃描）；$t=$ 全部歷史就是 exact search 本身。

【觀察】pair capacity 的實測（`solver3.c`）：對那 1,164 個通過 R1 的 $(B_3,g_4)$，分別用 $(g_3,g_4)$、$(g_2,g_4)$、$(g_1,g_4)$ 的 pair capacity（$k=2$）檢查每個 cell，**一個都沒有多排除**。原因是 $C(g_i,r_i)\cap C(g_4,r_4)$ 仍有數百個元素，它的 $\mathrm{cap}_2$ 幾乎等於 $m_2(r_4)$；真正的限制來自四個回應同時成立後剩下的那十幾個候選的排列結構。也就是說，階層從 $t=1$ 到 $t=2$ 在葉層沒有進步，這 1,164 個葉只能用完整 state 的 $\mathrm{Solv}_2$ 檢查。第三手層的 pair capacity（$k=3$）沒有測。

**Lemma 5.2（已知 symbol 集合時的回應數）【證明】** 若 $T$ 中所有 secret 的 symbol 集合同為 $U$，則任何一手在 $T$ 上至多 5 種回應；因此 $\mathrm{cap}_k(T)\le5^{k-1}$（$k\ge1$）。
*證明。* $A'+B'=\lvert\mathrm{set}(g')\cap U\rvert=:k'$ 在 $T$ 上為常數。$k'=5$ 時 $A'\in\{0,1,2,3,5\}$；$k'\le4$ 時 $A'\in\{0,\dots,k'\}$。兩種情形都至多 5 個值，再代入 Lemma 4.2。∎
這解釋了 $A+B=5$ 的四個類別 capacity 為何極小（$m_2\le5$、$m_3\le25$；實際是 4–5 與 9–19）。$p=c$ 時每一手至多 $p$ 種回應（含 win），這正是 Jäger–Peczarski 對 $ab(p,p)$ 的計數下界的來源。更一般的方向（未做）：把回應拆成「symbol 部分 $A+B$」與「排列部分 $A$」，分別對 symbol 集合的分布與排列做 capacity。

## 6. 上界：7 手策略

**Theorem C【計算】** 存在最壞情況 7 手的 strategy。
同一個搜尋核心改成「找到就停」（第二手 35 軌道、之後每層依最大 cell 排序、只試前幾個候選；$k\le3$ 仍窮舉），32 秒找到完整策略樹（15,820 個節點，`strategy7_tree.txt`）。`verify_strategy.py`（純 Python，與 solver 無共用程式碼）對 15120 個 secret 逐一重放：

| 手數 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|
| secret 數 | 1 | 2 | 62 | 1188 | 5760 | 7004 | 1103 |

最壞 7 手；平均 $83488/15120\approx5.5217$（沒有針對平均最佳化，只是上界見證）。

**Corollary.** $AB(5,9)=7$。

## 7. Exact-search 演算法規格

```
SOLVE(S, k, H)                      # H: 歷史 {(g_i, r_i)}；回傳 Solv_k(S)
 1  if |S| = 0: return True
 2  if k = 0:   return False
 3  if |S| = 1: return True
 4  if k = 1:   return False
 5  if |S| > cap bound for (H, k): return False            # R1 / R2
 6  if |S| <= 19 and some g separates S: return True       # Solv_2 檢查
 7  if k = 2:   return False
 8  Cand <- X 在 Stab(H) 下的軌道代表                      # S1 - S3
 9  for g in Cand:
10      n_r <- |S ∩ C(g,r)| for all r
11      drop g if some n_r > cap bound for (H + (g,r), k-1)   # R1 / R2
12      drop g if max_r n_r = |S|                             # R3
13      (optional) drop g if its partition is equal to / refined by an earlier candidate's   # R4 / R5
14  sort remaining g by (max_r n_r, sum_r n_r^2)
15  for g in order:
16      if all r != win (largest cell first): SOLVE(S ∩ C(g,r), k-1, H + (g,r)) then return True
17  return False
```

`AB(5,9)` $=\min\{D:\ \forall r\ne\mathrm{win},\ \texttt{SOLVE}(C(12345,r),\,D-1,\,\{(12345,r)\})\}$。

**每條 pruning rule 的 soundness：**

| 規則 | 內容 | soundness |
|---|---|---|
| S1 | 第一手固定為 12345 | Lemma 3.2 |
| S2、S3 | 下一手只取 $\mathrm{Stab}(H)$ 的軌道代表 | Lemma 3.4 |
| R1 | cell 大小 $\le m_{k}(r)$、$\le M(k)$ | Cor. 4.3；$m_2,m_3$ 用精確值，$k\ge4$ 用 $\min(\lvert C_r\rvert,M(4))$ 與其遞推上界 |
| R2 | pair capacity（未用於本次證明；實測對葉層無效） | Lemma 5.1 |
| R3 | 丟掉不分割 $S$ 的 guess | 此時子 state 仍是 $S$、剩 $k-1$ 手；若它可解，其見證在第 $k$ 層本來就會被試到（Lemma 1.2(b)） |
| R4 | 分割相同的 guess 只留一個（未用） | 子 state 族相同；win cell 的差別只在單點集，$k\ge2$ 時單點集必可解 |
| R5 | dominance：分割被另一個 guess 的分割加細者可丟（未用） | Lemma 1.2(a) |
| 第 6 行 | 小集合先做 $\mathrm{Solv}_2$ | 定義＋Lemma 1.2(b) |
| 排序、largest-cell-first | 只影響速度 | 不影響回傳值 |
| memo（未用） | key 必須是 state 的精確 canonical form；$\mathrm{Solv}_k$ 真可推到 $k'\ge k$，假可推到 $k'\le k$ | Lemma 1.2、3.1 |

**Exhaustive 的條件。** 回傳 False 只有在第 8–16 行沒有任何候選數上限、沒有逾時的情況下才是反證。`solver2` 把這兩件事印在結果行（`REFUTED (exhaustive)` 對 `TIMEOUT`／`no solution in the searched part`），find 模式的截斷只用於上界。

**Branch-and-bound、proof-number search 的位置。** 這是一棵 AND/OR 樹：OR＝codebreaker 選 guess，AND＝回應。上面的 DFS 是 depth-bounded 的 OR 節點窮舉＋AND 節點 fail-fast。proof-number／df-pn 可以取代第 14–16 行的固定順序：disproof number 小的 AND 子節點優先，等價於「先挑最容易被反證的 cell」。對本題 DFS 兩分鐘就結束，不需要；它的用處是**縮小 certificate**（替每個 $g_3$ 挑反證最便宜的見證 cell）。若要算期望值最佳策略（不是本文目標），才需要 Tanaka／Koyama–Lai 式的 cost branch-and-bound。

## 8. Lower-bound certificate

### 8.1 格式（`refutation_0A3B_k5.cert`，1.4 MB）

```
# header: class, guesses left
G2 <g2> |Stab|=<n> reps3=<m> BUCKET <r2> SIZE <|B2|>
  <g3> <r3> S        # |B2 ∩ C(g3,r3)| > m_3(r3)
  <g3> <r3> D        # B2 ∩ C(g3,r3) 不可在 3 手內解完（checker 自行窮舉 g4）
  ...
END <g2> <r2> REFUTED
```

一份完整的 depth-$D$ 不可能性 certificate 應包含：

1. **定義層**：$(p,c)$、碼的編號方式、回應編碼。
2. **Capacity 表**：$m_2(r)$、$m_3(r)$（各 18 個整數）與 $M(4)$。checker 必須自己重算，或檢查「對所有 $g'$ 不超過」的全稱敘述。
3. **根**：第一手與被選為障礙的類別 $r_1$。
4. **第二手層**：每個軌道代表的見證 cell $r_2$；以及「這些代表的軌道蓋住 $X$」的檢查方式（checker 自己枚舉 $\mathrm{Stab}(g_1)$ 的 2880 個元素）。
5. **第三手層**：每個 $(g_2,r_2)$ 之下，每個 $\mathrm{Stab}(g_1,g_2)$-軌道代表 $g_3$ 的見證 $(r_3,\ \mathrm{S}|\mathrm{D})$。
6. **葉層**（不存檔，由 checker 重算）：D 行的 $B_3$ 對全部 $g_4$ 的失敗原因。若要讓 checker 更快，可加存每個 $g_4$ 的見證回應（每個 $B_3$ 15120 bytes），以及 $\neg\mathrm{Solv}_2$ 葉的「每個 $g_5$ 的一對碰撞元素」。

本次的數量級：30 個 header、95,311 行；checker 的主要工作是 24,936 個 D 行 $\times$ 15120 個 $g_4$ 的直方圖。

### 8.2 走向 Lean／小型 verifier

- **純數學、可直接形式化的部分**：Lemma 1.2、3.1、3.2、3.4、4.2、Cor. 4.3、Lemma 5.1、5.2。這些不含任何大計算。
- **Theorem A**：只需 $18\times15120$ 個「相異回應數 $\le m_2(r)$」的有限事實（約 $2.3\times10^8$ 次 feedback 計算）。這是最適合先完成的 end-to-end 形式化目標；用 `native_decide` 或把 $m_2$ 的檢查拆成 18 個可平行的子目標即可。
- **Theorem B**：約 $3.8\times10^8$ 個 $(B_3,g_4)$、每個要掃 $\le218$ 個元素，另加 $m_3$ 的 $35\times15120^2$ 次位元運算。對 kernel reduction 太大；可行路線是 (i) 在 Lean 裡證明 checker 演算法的 soundness，再以 `native_decide`／編譯後執行；或 (ii) 保持現在的作法：小而獨立的 checker（`verify_refutation.py` 113 行）＋多實作交叉比對。
- **可以再縮小 checker 工作量的方向**：在第三手層用 $k=3$ 的 pair capacity（Lemma 5.1）把部分 D 行轉成純 size 行（未測；第四手層已測，無效，見 §5.4）；用 $r_1=r_2$ 時的交換對稱把第三手再減半。

## 9. 文獻定位

**$p\le4$ 已有精確值，$p=5$ 幾乎是空白。** $ab(2,c)$ 與 $ab(3,c)$ 有封閉公式，$ab(4,c)$ 在 $c\le13$ 有精確值、$c\ge14$ 上下界差 1；同一篇論文給出 $ab(5,5)=6$，並把 5 pegs 列為未來工作（[Jäger & Peczarski 2015](https://doi.org/10.1016/j.dam.2014.10.032)）。$ab(4,10)=7$ 更早由 KWB 找上界、PPBB 證下界得到（[Chen et al. 2007](https://doi.org/10.1016/j.ejor.2006.08.058) (not read in full)）。5×10 這次只找到一個 2026 年公開的構造性 7 手上界（GitHub: [Weijie608/Bulls-and-Cows-5-Digit-Solver](https://github.com/Weijie608/Bulls-and-Cows-5-Digit-Solver)），作者明言沒有下界。這次搜尋沒有找到 $ab(5,9)$ 的已發表值。

**下界方法有三種血統，本文是把它們接起來。** PPBB 是以 pigeonhole 剪枝的 backtracking：對 4×10 先由第一手後 1440 個候選的類別得到高度至少 6，再以電腦回溯排除 6（[Chen et al. 2007](https://doi.org/10.1016/j.ejor.2006.08.058) (not read in full)；1440 這個細節來自同一組作者 2004 年會議版的搜尋片段）。Jäger 與 Peczarski 不直接搜大 $c$：他們用空回應的對手論證把任意 $c$ 化約到小 $c$（$ab_*(p,c)\ge1+ab_*(p,c-p)$），再以四條 reduction rule（刪色、換色、換列、合併列集合不交的顏色）消去同構 state，交給由他們的 Mastermind 程式改寫的搜尋（[Jäger & Peczarski 2015](https://doi.org/10.1016/j.dam.2014.10.032)）。Tanaka 做的是期望值最佳化的完全搜尋，但他的下界表以 $n\le14$、$\le127$、$\le864$ 分段，這三個門檻正是 4×10 的 $M(2),M(3),M(4)$（[Tanaka 1996](https://doi.org/10.48550/arXiv.2207.04845)）。本文的做法等於 PPBB 的骨架，加上 Tanaka 型的精確 capacity 並細分到每個回應，再加上 stabilizer 軌道。和 PPBB 相比，差別在 pigeonhole 的洞數：用 18 的冪次時 depth 5 都排除不了，用 Lemma 4.2 的精確值時 depth 5 不需搜尋、depth 6 的第四手層只剩 1,164 個葉。

**對稱性處理的精細程度決定 $p=5$ 是否可行。** Tanaka 用三類置換（候選集合中未出現的數字、先前未猜過的數字、把 guess 序列映回自身的位置與數字置換）把 4×10 的第二手降到 19 種、第三四手平均約 1900 種，他自己的評語是效果不大（[Tanaka 1996](https://doi.org/10.48550/arXiv.2207.04845)）。Ville 對可重複顏色的 Mastermind 用 free color／zero color 的簽名來合併等價 guess（[Ville 2013](https://doi.org/10.48550/arXiv.1305.1010)）。Klimoš 與 Kučera 把一般 deductive game 寫成邏輯公式，以 Bliss 做圖同構合併等價實驗，但下界只用 $\lceil\log_{\mathrm{Out}}\lvert\mathrm{Val}\rvert\rceil$，也沒有報告 Bulls and Cows 的數值（[Klimoš & Kučera 2014](https://doi.org/10.48550/arXiv.1407.3926)）。本文只用了 stabilizer 軌道（S1–S3），因為精確 capacity 已經把搜尋壓到兩分鐘；完整的 canonical-state memo 要到 $(5,10)$ 以上才可能變成必要。

**可重複顏色的 Mastermind 定理不能搬過來。** Generalized Mastermind 的最壞情況結果（[Jäger & Peczarski 2009](https://doi.org/10.1016/j.ipl.2009.02.016) (not read in full)）所依賴的碼空間（$c^p$）、可用的 guess、回應集合都不同；AB game 特有的現象——$c<2p$ 時 $A+B\ge2p-c$、$(p-1)$A1B 不可達、symbol 集合已知後回應數塌縮到至多 $p$ 種——在那裡都不存在。只有黑釘的 AB 變體回應更少，bound 也不能直接比較（[El Ouali et al. 2018](https://doi.org/10.3390/g9010002) (not read in full)）。3×n 的 structural reduction 處理的是 $n\to\infty$ 的公式，與固定 $(5,9)$ 的 exact search 目標不同，而且 Jäger 與 Peczarski 認為該文對公式的證明不完整（[Huang & Lin 2010](https://doi.org/10.1007/978-3-642-12993-3_16) (not read in full)）。

Coverage: 上述論文是透過擷取工具對全文所做的自動摘要讀到的，不是原文本身；標了 (not read in full) 的只讀到摘要或搜尋片段，引用其中的確切數字前請對照原文。這次沒有對 preprint server 做系統性搜尋，所以「$ab(5,9)$ 尚無已發表值」只代表這次搜尋沒找到。

## 10. 觀察與猜想

**實驗觀察（都不是證明的一部分）**

- 【觀察 O1】30 個非平凡第二手軌道中，被反證的都是**最大的 cell**；沒有一個需要看第二大的 cell。
- 【觀察 O2】§5.3 的表：naive cap 讓 93.8% 的第三手、數十萬個第四手通過 size 檢查。
- 【觀察 O3】pair capacity 對最後 1,164 個葉的排除數是 0（§5.4）。
- 【觀察 O4】0A2B 類（3120 個候選）同樣無法在 5 手內解完（`solver2`，exhaustive，190 s，第四手層剩 1,234 個葉）；1A2B 類（2520 個候選）的檢查跑了約 10 分鐘後被中止：已處理完的 10 個第二手軌道全部被反證，其餘 25 個未知。所以 depth 6 至少有 2 個彼此獨立的障礙類（含 0A3B）。0A3B 以外的類別只有單一實作，沒有另外複核。
- 【計算，單一實作】`abgen.c` 給出 $ab(5,6)=ab(5,7)=6$。$ab(5,8)\ge6$（capacity：$M(5)\le6106<6720$）；是否等於 6 未定，同一支程式在 D=6 上試了兩次（約 10 分鐘與 5 分鐘）都沒有結束，既沒找到 6 手解也沒完成反證。

**猜想**

- 【猜想 C1】$AB(5,10)=7$。上界已有公開的構造；下界需要對 30240 個碼重做 §5 的搜尋，或先證明 C2。
- 【猜想 C2】$ab(p,c)\le ab(p,c+1)$ 對所有 $p\le c$ 成立。這次查到的只有帶 dummy color 的變體 $ab_*$ 的單調性（Jäger–Peczarski）。
- 【猜想 C3】第三手層的 pair capacity（Lemma 5.1，$k=3$）能把多數 D 行變成純 size 行，使 certificate 的葉層工作量降一個數量級。未測。
- 【文獻中的猜想】Jäger 與 Peczarski 猜測 $ab(p,c)$ 隨 $c/p$ 成長；$ab(5,5..7)=6$、$ab(5,9)=7$ 與之不矛盾。

## 11. 重現方式

```
mkdir -p out
gcc -O2 -march=native -o basic    src/basic.c    && ./basic       # §2–§3 的數字、out/second_guess_table.csv（2 s）
gcc -O2 -march=native -o capacity src/capacity.c && ./capacity    # Prop. 4.4（5 s）
python3 src/verify_depth5.py                                      # Theorem A（20 s）
gcc -O2 -march=native -o solver2  src/solver2.c
./solver2 0 3 5 0 0 3600 0 1000 out/refutation_0A3B_k5.cert       # Theorem B（單核 118 s）
python3 src/verify_refutation.py out/refutation_0A3B_k5.cert 0 3  # 獨立檢查（約 11 分鐘）
gcc -O2 -march=native -o strategy src/strategy.c
./strategy 7 2 4 1200 out/strategy7_tree.txt                      # Theorem C（32 s）
python3 src/verify_strategy.py out/strategy7_tree.txt             # 獨立檢查（<1 s）
gcc -O2 -march=native -DP=4 -DC=10 -o abgen src/abgen.c && ./abgen   # 通用 (p,c)；改 -DP -DC
```

`solver2 A B 5 ntry4 ntry3 tlimit g2lo g2hi cert [tree]`：`ntry<=0` 表示該層窮舉；結果行會區分 `REFUTED (exhaustive)`、`SOLVABLE`、`TIMEOUT`。記憶體約 320 MB（$15120^2$ 的 feedback 表＋2880 個群元素）。時間是在 2 核雲端容器上量的。

| 檔案 | 內容 |
|---|---|
| `src/ab59_common.h` | 碼表、feedback、$15120^2$ 表 |
| `src/basic.c` | 可達回應、類別大小、35 軌道、各類別的第二手 minimax |
| `src/capacity.c` | $m_2,m_3,M(3),M(4)$ |
| `src/solver2.c` | 主程式：精確 capacity＋S1–S3，輸出 refutation log／策略樹 |
| `src/solver3.c` | `solver2`＋pair capacity 統計（§5.4） |
| `src/solver.c` | 第一版：naive cap，只用來量 §5.3 的對照數字 |
| `src/strategy.c` | 找完整策略樹（上界） |
| `src/abgen.c` | 通用 $(p,c)$ 版本，用已發表值驗證 |
| `src/verify_depth5.py`、`src/verify_refutation.py`、`src/verify_strategy.py` | 三個獨立 checker |
| `out/refutation_0A3B_k5.cert` | Theorem B 的 refutation log |
| `out/strategy7_tree.txt` | Theorem C 的策略樹 |
| `out/second_guess_table.csv` | 18 個類別 × 35 個第二手軌道的完整分割表 |
| `out/refutation_0A2B_k5.cert` | 0A2B 類的 refutation log（觀察 O4，未另外複核） |
| `out/*.log` | 各程式的原始輸出 |

## 12. 限制與下一步

- 這是 computer-assisted 的結果，沒有經過形式化驗證或同儕審查。三套實作都出自同一位作者，彼此不算獨立；最有價值的外部檢查是由第三方以自己的程式重寫 `verify_refutation.py` 的邏輯再跑一次。
- 「3840」「852」這兩個起始數值沒有先前的程式可對照，是以重算後數值相符確認的。計算在 2 核的容器上執行。
- 下一步依投入由小到大：(1) 把 Theorem A 做成 Lean 的 end-to-end 證明；(2) 以 df-pn 與第三手層 pair capacity 縮小 Theorem B 的 certificate；(3) 對 $(5,10)$ 重做 depth 6 的反證以確定 $AB(5,10)$；(4) 求 $(5,9)$ 的期望值最佳策略。
