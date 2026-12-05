# Computer-Assisted Proof Framework for the Generalized AB Game without Repetition `AB(p, c)`

## 1. Problem Definition & Main Results

For integers $1 \le p \le c$, the **Generalized AB Game without repetition**, denoted $\mathrm{AB}(p, c)$, has:
- **Alphabet**: $\Sigma_c = \{0, 1, \dots, c-1\}$.
- **Secret / Legal Guess Space**: $\mathcal{X}_{p,c} = \{(x_0, \dots, x_{p-1}) \in \Sigma_c^p : x_i \neq x_j \text{ for } i \neq j\}$, of cardinality $N = P(c, p) = \frac{c!}{(c-p)!}$.
- **Feedback Function**: For $g, s \in \mathcal{X}_{p,c}$, $\mathrm{fb}(g, s) = (A, B)$ where
  $$A(g, s) = |\{j \in \{0,\dots,p-1\} : g_j = s_j\}|, \qquad B(g, s) = |\{g_0,\dots,g_{p-1}\} \cap \{s_0,\dots,s_{p-1}\}| - A(g, s).$$
- **Objective**: $\mathrm{AB}(p, c)$ is the minimum worst-case number of guesses required by an adaptive strategy (allowed any legal guess $g \in \mathcal{X}_{p,c}$ at each step) to identify every secret $s \in \mathcal{X}_{p,c}$, where the final guess achieving $(p, 0)$ (exact match $g = s$) is counted.

### 1.1 Independent Verification of `AB(5, 9)` Benchmark Clues

Before any search, all prior clues for $\mathrm{AB}(5, 9)$ were independently recomputed from scratch by both the Python reference (`reference/ab_ref.py`) and the Rust engine (`ab-core`):

| Metric | Prior Clue | Independent Python | Independent Rust | Match |
|---|---:|---:|---:|---|
| Secret count $P(9, 5)$ | 15,120 | 15,120 | 15,120 | Exact |
| `0A3B` candidate count after canonical $g_0$ | 3,840 | 3,840 | 3,840 | Exact |
| Second-guess orbits under $\mathrm{Stab}([g_0])$ | — | 35 (sum = 15,120) | 35 (sum = 15,120) | Exact |
| Optimal second-guess worst bucket on `0A3B` | 852 | 852 (`[1,0,5,6,7]`) | 852 (`1,0,5,6,7`) | Exact |

### 1.2 Phase 1 Benchmark Results: `AB(5, 5)` through `AB(5, 11)`

All upper-bound strategy certificates and lower-bound impossibility certificates below were independently verified from scratch by the zero-dependency standalone verifier `ab-verifier` (which shares zero code with `ab-core` or `ab-solver` and never trusts stored candidate sets).

| $c$ | Secret Count $P(c,5)$ | $M(5,c)$ | Verified LB | Verified UB | Exact $\mathrm{AB}(5,c)$ | States Explored (LB / UB) | Runtime (LB / UB) | Peak Memory (LB / UB) | Verifier Time (LB / UB) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **5** | 120 | 4 | **6** | **6** | **6** | 248 (combined) | 0.263 s | 4.64 MB | 0.003 s / 0.002 s |
| **6** | 720 | 9 | **6** | **6** | **6** | 2,619 (combined) | 0.279 s | 6.28 MB | 0.006 s / 0.004 s |
| **7** | 2,520 | 13 | **6** | **6** | **6** | 10,337 (combined) | 0.665 s | 8.64 MB | 0.069 s / 0.012 s |
| **8** | 6,720 | 16 | **7** | **7** | **7** | 55,383 / 2,238 | 1,530.81 s / 2.39 s | 17.42 MB / 8.29 MB | 527.58 s / 0.053 s |
| **9** | 15,120 | 18 | **7** | **7** | **7** | 21,640 / 18,486 | 112.28 s / 19.03 s | 22.98 MB / 13.00 MB | 105.76 s / 0.064 s |
| **10** | 30,240 | 19 | **7** | **7** | **7** | 9 / imported d7 (d8: 9,745) | 5.03 s / imported (d8: 5.04 s) | 11.73 MB / — (d8: 20.89 MB) | 0.826 s / 0.361 s (d8: 0.058 s) |
| **11** | 55,440 | 19 | **7** | **8** | **$[7, 8]$** | 0 / 20,333 | 2.18 s / 47.53 s | 6.58 MB / 35.64 MB | 2.471 s / 0.123 s |

**Key Phase 1 Discoveries:**
1. **Exact values established and independently certified**:
   $$\mathrm{AB}(5, 5) = 6, \quad \mathrm{AB}(5, 6) = 6, \quad \mathrm{AB}(5, 7) = 6, \quad \mathrm{AB}(5, 8) = 7, \quad \mathrm{AB}(5, 9) = 7, \quad \mathrm{AB}(5, 10) = 7.$$
   - For $\mathrm{AB}(5, 10)$, the lower bound $\mathrm{AB}(5, 10) \ge 7$ is certified purely by capacity bounds in 0.826 s (`7` `BRANCH` nodes, `35,115` `CAP` leaves, `0` `BASE3` leaves). The upper bound $\mathrm{AB}(5, 10) \le 7$ is certified by `results/ab_5_10/ab_5_10_upper_d7.strategy.cert` (32,929 nodes, `avg = 5.9317`, imported from `ab5/out/xcheck/ab_5_10_upper_k7.json` and independently verified across all 30,240 secrets by `ab-verifier` in 0.361 s); an additional 8-guess tree (`ab_5_10_upper_d8.strategy.cert`, 38,995 nodes, only 63/30,240 secrets at depth 8) produced natively by beamed search is also archived.
2. **Tight verified bounds for $\mathrm{AB}(5, 11)$**: $7 \le \mathrm{AB}(5, 11) \le 8$.
   - The lower bound $\mathrm{AB}(5, 11) \ge 7$ is certified purely by capacity bounds in 2.471 s (`2` `BRANCH` nodes, `36` `CAP` leaves, `0` `BASE3` leaves).
   - The upper bound $\mathrm{AB}(5, 11) \le 8$ is certified by a 70,932-node tree (`avg = 6.3100`) in which 828 of 55,440 secrets require 8 guesses. At depth 7, 17 of the 19 first-guess feedback branches (covering 32,640 of 55,440 secrets) have verified depth-7 sub-strategies archived in `results/ab_5_11/branches/`; bounded heuristic attempts on the remaining two branches `0A1B` (7,200 secrets) and `0A2B` (15,600 secrets) did not find depth-7 sub-strategies (non-exhaustive; details in `results/ab_5_11/analysis_ab511.txt`).

---

## 2. Soundness Proofs of Symmetry Reduction & Pruning

Every reduction implemented in `ab-solver` and verified by `ab-verifier` is mathematically sound for arbitrary $1 \le p \le c$.

### 2.1 Symmetry Group and Exact Stabilizer Factorization

**Proposition 1 (Feedback Invariance).**
Let $G_{p,c} = S_c \times S_p$ act on $\mathcal{X}_{p,c}$ via the left action
$$(\tau(x))_{\rho(j)} = \sigma(x_j) \qquad \forall j \in \{0,\dots,p-1\}, \quad \tau = (\sigma, \rho) \in S_c \times S_p.$$
Then $\mathrm{fb}(\tau(g), \tau(s)) = \mathrm{fb}(g, s)$ for all $g, s \in \mathcal{X}_{p,c}$, and $\tau(g) = \tau(s) \iff g = s$.

*Proof.* Since $\sigma$ and $\rho$ are bijections, $\{j : (\tau(g))_{\rho(j)} = (\tau(s))_{\rho(j)}\} = \{j : \sigma(g_j) = \sigma(s_j)\} = \{j : g_j = s_j\}$, preserving $A$. Likewise, $\{\tau(g)_k\} \cap \{\tau(s)_k\} = \sigma(\{g_j\}) \cap \sigma(\{s_j\}) = \sigma(\{g_j\} \cap \{s_j\})$, preserving $A + B$, hence $B$. $\square$

**Theorem 1 (Exact History Stabilizer Factorization).**
For any non-empty guess history $H = (g^{(1)}, \dots, g^{(t)})$, let $U = \bigcup_{i=1}^t \{g^{(i)}_0, \dots, g^{(i)}_{p-1}\}$ be the used symbols and $\bar{U} = \Sigma_c \setminus U$ the unused symbols. Define the stabilizer
$$\mathrm{Stab}(H) = \{ (\sigma, \rho) \in S_c \times S_p : (\sigma, \rho)(g^{(i)}) = g^{(i)} \;\forall i = 1,\dots,t \}.$$
Then:
1. Every $\tau \in \mathrm{Stab}(H)$ preserves the compatible candidate set $S(H) = \{s \in \mathcal{X}_{p,c} : \mathrm{fb}(g^{(i)}, s) = r^{(i)} \;\forall i\}$.
2. Each $\rho \in S_p$ uniquely determines $\sigma|_U$ via $\sigma(g^{(i)}_j) = g^{(i)}_{\rho(j)}$ whenever consistent and bijective on $U$, while $\sigma|_{\bar{U}} \in \mathrm{Sym}(\bar{U})$ is completely unconstrained. Hence
   $$\mathrm{Stab}(H) \cong H_{\mathrm{pos}} \times \mathrm{Sym}(\bar{U}), \qquad |H_{\mathrm{pos}}| \le p!.$$
3. For any legal guess $g$, its lexicographically smallest $\mathrm{Stab}(H)$-orbit representative is computed in $O(|H_{\mathrm{pos}}| \cdot p)$ time without enumerating $|\bar{U}|!$, by mapping unused symbols of $g$ in order of first appearance to the smallest elements of $\bar{U}$.

*Soundness for Search & Verification.* If $g' = \tau(g)$ with $\tau \in \mathrm{Stab}(H)$, then transporting any depth-$d$ strategy (or refutation) starting at $g$ by $\tau$ yields a valid depth-$d$ strategy (or refutation) starting at $g'$. Thus at any OR-node `(S(H), d)`, it is both necessary and sufficient to test one representative per $\mathrm{Stab}(H)$-orbit. In `ab-verifier`, `BRANCH` verification never trusts the solver's orbit count or canonicalization: it explicitly marks the full $\mathrm{Stab}(H)$-orbit of each listed representative and asserts 100% coverage of all $P(c, p)$ legal guesses.

### 2.2 Exact & Sound Capacity Bound Hierarchy (`cap_k`)

For any candidate subset $T \subseteq \mathcal{X}_{p,c}$, define $\mathrm{cap}_k(T)$ as the maximum number of secrets in $T$ that any adaptive $k$-guess strategy (using any legal guesses in $\mathcal{X}_{p,c}$) can identify within $k$ guesses.

**Theorem 2 (Capacity Recurrence & Bucket Monotonicity).**
1. $\mathrm{cap}_0(T) = 0$, $\mathrm{cap}_1(T) = \min(1, |T|)$, and $\mathrm{cap}_2(T) = \max_{g \in \mathcal{X}_{p,c}} |\{\mathrm{fb}(g, s) : s \in T\}|$.
2. For $k \ge 2$,
   $$\mathrm{cap}_k(T) = \max_{g \in \mathcal{X}_{p,c}} \left( \mathbf{1}[g \in T] + \sum_{r \neq (p,0)} \mathrm{cap}_{k-1}\big(T \cap C(g, r)\big) \right).$$
3. **Monotonicity**: $T \subseteq U \implies \mathrm{cap}_k(T) \le \mathrm{cap}_k(U)$.
4. **Symmetry**: $\mathrm{cap}_k(C(g, r)) = \mathrm{cap}_k(C(g_0, r))$ for every legal guess $g$, hence
   $$\mathrm{cap}_k(\mathcal{X}_{p,c}) = 1 + \sum_{r \neq (p,0)} \mathrm{cap}_{k-1}(C(g_0, r)).$$
5. **History-Aware Bound**: If $S(H) \subseteq \bigcap_{i=1}^t C(g^{(i)}, r^{(i)})$ and $|S(H)| > \min\big(\mathrm{cap}_d(\mathcal{X}_{p,c}), \min_i \mathrm{cap}_d(C(g_0, r^{(i)}))\big)$, then $S(H)$ is provably unsolvable in $d$ guesses.

Using Theorem 2, both `ab-solver` and `ab-verifier` independently compute from scratch:
- Exact $\mathrm{cap}_2(\mathcal{X}_{p,c})$ and exact $\mathrm{cap}_2(C(g_0, r))$ for all non-terminal $r$;
- Exact $\mathrm{cap}_3(\mathcal{X}_{p,c})$ and exact $\mathrm{cap}_3(C(g_0, r))$ via $\mathrm{Stab}([g_0, g_2])$-orbit reduction;
- Exact $\mathrm{cap}_4(\mathcal{X}_{p,c}) = 1 + \sum_{r \neq (p,0)} \mathrm{cap}_3(C(g_0, r))$;
- Sound upper bound $\overline{\mathrm{cap}}_4(C(g_0, r)) = \max_{g_2 \in \mathrm{Reps}(\mathrm{Stab}([g_0]))}\big(\mathbf{1}[g_2 \in C(g_0, r)] + \sum_{r_2 \neq (p,0)} \min(|C(g_0,r)\cap C(g_2,r_2)|, \mathrm{cap}_3(C(g_0,r)), \mathrm{cap}_3(C(g_0,r_2)))\big)$;
- Sound upper bound $\overline{\mathrm{cap}}_5(\mathcal{X}_{p,c}) = 1 + \sum_{r \neq (p,0)} \overline{\mathrm{cap}}_4(C(g_0, r))$.

| $c$ | $P(c,5)$ | Naive $I_3$ | Exact $\mathrm{cap}_3$ | Naive $I_4$ | Exact $\mathrm{cap}_4$ | Naive $I_5$ | Sound $\overline{\mathrm{cap}}_5$ | Instant LB |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 120 | 21 | **18** | 85 | **56** | 120 | **119** ($<120$) | $\ge 6$ |
| 6 | 720 | 91 | **60** | 720 | **245** | 720 | **653** ($<720$) | $\ge 6$ |
| 7 | 2,520 | 183 | **128** | 2,380 | **716** | 2,520 | **2,433** ($<2,520$) | $\ge 6$ |
| 8 | 6,720 | 273 | **181** | 4,369 | **1,306** | 6,720 | **5,417** ($<6,720$) | $\ge 6$ |
| 9 | 15,120 | 343 | **218** | 6,175 | **1,853** | 15,120 | **9,794** ($<15,120$) | $\ge 6$ |
| 10 | 30,240 | 381 | **237** | 7,240 | **2,226** | 30,240 | **14,316** ($<30,240$) | $\ge 6$ |

Remarkably, $\overline{\mathrm{cap}}_5(\mathcal{X}_{5,c}) < P(c, 5)$ for **every** $c \in \{5,\dots,10\}$ (even $119 < 120$ at $c=5$!), yielding instant 1-node `CAP` lower-bound certificates proving $\mathrm{AB}(5, c) \ge 6$ in under 1 second!

### 2.3 Dominated Guess Elimination, Canonical Memoization & Elementary Proof Rules

- **Partition-Refinement Dominance**: Any uninformative guess $g$ mapping all of $S$ into a single non-terminal bucket is strictly dominated for $d \ge 2$ by any guess splitting $S$ (eliminated in upper-bound search; in refutations, its child is at strictly smaller depth $d-1$).
- **Canonical-State Memoization**: For $|S| \le 128$, `canonicalize_candidate_set` computes an invariant-guided $S_c \times S_p$ canonical representative `(canon_S, tau)` always satisfying $\tau(S) = \text{canon\_S}$ (zero false-equivalence risk). Reused refutations emit explicit `ISO target sigma rho` witness edges verified via $S_{\text{target}} \subseteq \tau(S)$ in strict topological DAG order.
- **Refutation Verifier TCB (7 Rules)**: `BASE0` ($d=0, |S|\ge 1$), `BASE1` ($d=1, |S|\ge 2$), `BASE2` ($d=2$, exhaustive check that no guess separates $S$), `BASE3` ($d=3$, exhaustive check that every guess produces a bucket failing `CAP(2)` or `BASE2`), `CAP` ($|S| > \mathrm{UB}_{\mathrm{cap}}(d, H)$), `BRANCH` (100% $\mathrm{Stab}(H)$-orbit coverage of $\mathcal{X}_{p,c}$), and `ISO` (bijection + topological subset check).

---

## 3. Cross-Dimensional Empirical Table & General Theorems

To analyze structural laws and conjectures beyond $p = 5$, we solved and independently verified **25 exact instances** across $p \in \{1, 2, 3, 4, 5\}$ (including classic 1A2B $\mathrm{AB}(4, 10) = 7$ in 1.57 s):

| $p \setminus \Delta = c - p$ | $\Delta=0$ | $\Delta=1$ | $\Delta=2$ | $\Delta=3$ | $\Delta=4$ | $\Delta=5$ | $\Delta=6$ | $\Delta=7$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **$p=1$** | **1** | **2** | **3** | **4** | **5** | **6** | **7** | **8** |
| **$p=2$** | **2** | **3** | **3** | **4** | — | — | — | — |
| **$p=3$** | **4** | **4** | **4** | **5** | **5** | **6** | **6** | **6** |
| **$p=4$** | **5** | **5** | **5** | **6** | **6** | **6** | **7** | — |
| **$p=5$** | **6** | **6** | **6** | **7** | **7** | **7** | **$[7,8]$** | — |

### 3.1 General Theorems for Arbitrary `AB(p, c)`

**Theorem 3 (Exact Attainable Feedback Alphabet Formula).**
For all $1 \le p \le c$, let $L = \max(0, 2p - c)$. The exact number of attainable non-terminal feedbacks is
$$M(p, c) = \frac{(p+1)(p+2) - L(L+1)}{2} - 2.$$
In particular, $M(p, c)$ is strictly increasing on $c \in [p, 2p]$ and **saturates** for all $c \ge 2p$ at $M_{\max}(p) = \frac{p(p+3)}{2} - 1$.

*Proof.* By pigeonhole, $A + B \ge 2p - c$ and $A + B \le p$. Counting integer pairs $(A, B) \ge (0,0)$ with $L \le A+B \le p$ gives $\sum_{k=L}^p (k+1) = \frac{(p+1)(p+2) - L(L+1)}{2}$. Exactly two pairs in this range are excluded: the terminal $(p, 0)$ and the impossible $(p-1, 1)$ (fixing $p-1$ positions leaves only 1 position, which cannot be a misplaced match). Every remaining pair is realized against $g_0 = (0,\dots,p-1)$. Note that when $p = c$, $L = p$, so $(p-1, 0)$ is already excluded by $L = p$, leaving $M(p, p) = p - 1$. $\square$

**Theorem 4 (Second-Guess Orbit Stabilization).**
Under $\mathrm{Stab}([g_0]) \cong S_p \times S_{c-p}$, the number of second-guess orbits $|\mathcal{X}_{p,c} / \mathrm{Stab}([g_0])|$ increases strictly on $c \in [p, 2p]$ and is **constant for all $c \ge 2p$** (for $p=5$: $7, 19, 28, 33, 35, 36, 36, \dots$).

*Proof.* Any second guess $g_2$ uses at most $p$ symbols from $\Sigma_c \setminus \{0,\dots,p-1\}$. Since $S_{c-p}$ acts transitively on ordered $k$-tuples of unused symbols for every $k \le \min(p, c-p)$, once $c - p \ge p$ (i.e., $c \ge 2p$), every $k \in \{0,\dots,p\}$ is realizable and no new orbit types can appear. $\square$

**Theorem 5 (Black-Peg Permutation Mastermind Equivalence at $c = p$).**
When $c = p$, $A(g, s) + B(g, s) = p$ identically for all $g, s \in \mathcal{X}_{p,p}$, so $B$ carries zero information beyond $A$. Thus $\mathrm{AB}(p, p)$ is identical to black-peg Permutation Mastermind with $M(p, p) = p - 1$, yielding the information bound
$$\mathrm{AB}(p, p) \ge \left\lceil \log_{p-1}\big((p-2)p! + 1\big) \right\rceil \sim p - \frac{p}{\ln p}.$$

**Theorem 6 (Adversary `0A0B` Linear Lower Bound in $c$).**
For any $p \ge 1$ and $c \ge p$, let $\mathrm{AB}_{\mathrm{pad}}(p, u)$ denote the worst-case guesses needed to identify a secret in $\mathcal{X}_{p, u}$ when the player may also query arbitrarily many known-absent ("dummy") symbols. Then
$$\mathrm{AB}(p, c) \ge \left\lfloor \frac{c - p}{p} \right\rfloor + \mathrm{AB}_{\mathrm{pad}}\big(p, \, p + ((c - p) \bmod p)\big).$$
In particular, $\mathrm{AB}(1, c) = c$ identically, and for every fixed $p \ge 2$, $\mathrm{AB}(p, c) = \Omega(c / p)$ grows **linearly** in $c$ (never logarithmically!), matching the saturation of $M(p, c)$ at $c = 2p$.

*Proof.* For each of the first $q = \lfloor (c-p)/p \rfloor$ turns, the adversary answers `0A0B`. Since each guess queries at most $p$ previously unseen symbols, after $q$ turns at least $u = c - qp \ge p$ symbols remain completely untouched, and all $P(u, p)$ permutations of these $u$ symbols remain compatible with the `0A0B` history, while the queried symbols act purely as known-absent dummy probes. Solving the residual game requires at least $\mathrm{AB}_{\mathrm{pad}}(p, u)$ further guesses. $\square$

### 3.2 Conjectures & Structural Analysis of `AB(5, c)`

1. **Initial Plateau Conjecture (Conjecture A)**: For all $p \ge 3$,
   $$\mathrm{AB}(p, p) = \mathrm{AB}(p, p+1) = \mathrm{AB}(p, p+2) = p + 1, \qquad \mathrm{AB}(p, p+3) = \mathrm{AB}(p, p+4) = p + 2.$$
   *Mechanism*: Although $P(c, p)$ grows 21-fold from $c=5$ ($120$) to $c=7$ ($2,520$), $M(5, c)$ simultaneously expands from $4 \to 9 \to 13$, increasing per-query channel capacity $\log_2 M$ fast enough to absorb the growth of $\log_2 P(c, p)$. At $c = p+3$ ($c=8$ for $p=5$), channel expansion slows ($13 \to 16$) while $P(c, p)$ grows to $6,720$, forcing the jump to $p+2$.
2. **Asymptotic Conjecture for `AB(5, c)` (Conjecture B)**: By Theorem 6 and the `0A0B` padding baseline ($\mathrm{AB}_{\mathrm{pad}}(5, 5) = 5$ since $\overline{\mathrm{cap}}_4(\text{0A0B}) = 61 < 120$), $\mathrm{AB}(5, c)$ transitions from the channel-expansion plateau ($6$ on $c \in [5,7]$, $7$ on $c \in [8,9]$) into a linear regime of slope $\sim 1/5$ per extra symbol for $c \ge 2p = 10$ (specifically $\mathrm{AB}(5, c) = \lfloor c/5 \rfloor + 5 + \varepsilon_c$ with $\varepsilon_c \in \{0, 1, 2\}$).
3. **Phase-Transition Hardness Inversion (How Pruning & Symmetry Scale with $c$)**:
   A striking empirical phenomenon emerged in our depth-6 lower-bound proofs:
   - $\mathrm{AB}(5, 8)$ ($N = 6,720$): **1,530.8 s**, `44,449` `BASE3` leaves, `21,527` `CAP` leaves (**hardest**).
   - $\mathrm{AB}(5, 9)$ ($N = 15,120$): **112.3 s**, `21,450` `BASE3` leaves, `73,268` `CAP` leaves (**14× faster**).
   - $\mathrm{AB}(5, 10)$ ($N = 30,240$): **5.03 s**, **`0` `BASE3` leaves**, `35,115` `CAP` leaves (**304× faster** than $c=8$!).
   *Explanation*: For fixed refutation depth $d=6$, refutation difficulty is **non-monotone in $N$** — it peaks sharply right above the phase transition ($c = 8$, where $\mathrm{AB}(5, 8)$ barely crosses from 6 to 7, with only 60/6,720 depth-7 secrets!). Near the threshold, sub-buckets sit well below $\mathrm{cap}_3$ and $\mathrm{cap}_4$, forcing exhaustive `BASE3` checks; as $c$ increases to 9 and 10, bucket sizes outgrow $\mathrm{cap}_3$ and $\overline{\mathrm{cap}}_4$, causing `CAP` pruning to collapse the refutation tree exponentially while $|\mathrm{Stab}([g_0])| = 5!(c-5)!$ simultaneously grows from $720 \to 2,880 \to 14,400$ with orbits saturating at 36.

---

## 4. Reproducibility & Certificate Checksums

All experiments were executed on a 12th Gen Intel Core i5-1235U (10 physical cores / 12 logical threads, 31.71 GB RAM), Windows, compiled with `rustc 1.91.1 (ed61e7d7e 2025-11-07)` and `RUSTFLAGS="-C target-cpu=native"`. Full per-run JSON logs and manifest are stored in `results/manifest.json`.

| Instance | Certificate | Size (B) | SHA-256 Checksum | Independent Verifier |
|---|---|---:|---|---|
| `AB(5,5) <= 6` | `results/ab_5_5/ab_5_5_upper_d6.strategy.cert` | 3,623 | `4a9a46bb5f9f5c07b841b970391f047bebe29a37a7741cf8bc67d10df7ac5548` | VERIFIED (0.002 s) |
| `AB(5,5) >= 6` | `results/ab_5_5/ab_5_5_lower_d5.refute.cert` | 61 | `a7985ee63783f5a2a917e0c832717be7ca1973d025562fac7b43211e6e2edcd1` | VERIFIED (0.003 s) |
| `AB(5,6) <= 6` | `results/ab_5_6/ab_5_6_upper_d6.strategy.cert` | 21,323 | `fe2c8b8d1afffdebd1896e6a1626a14224d0381b375b876c461275dad9a09787` | VERIFIED (0.004 s) |
| `AB(5,6) >= 6` | `results/ab_5_6/ab_5_6_lower_d5.refute.cert` | 61 | `688e930bc877c29dc53cd4bbd14481af3d921b431a0ccf7667582abbf6b98d38` | VERIFIED (0.006 s) |
| `AB(5,7) <= 6` | `results/ab_5_7/ab_5_7_upper_d6.strategy.cert` | 76,018 | `6387c8eeb488c204c198c6fde85a9baca0bad704f57b35075582fbfeb9b5f9c3` | VERIFIED (0.012 s) |
| `AB(5,7) >= 6` | `results/ab_5_7/ab_5_7_lower_d5.refute.cert` | 61 | `2154510a9657dfcefad0e0e9471b94245d0b04e2b835ec10512de8f4eaa3218e` | VERIFIED (0.069 s) |
| `AB(5,8) <= 7` | `results/ab_5_8/ab_5_8_upper_d7.strategy.cert` | 231,376 | `2e19707fae3a579b522e0cad4df1511cc499a77f7abf18946000bfb8b711c513` | VERIFIED (0.053 s) |
| `AB(5,8) >= 7` | `results/ab_5_8/ab_5_8_lower_d6.refute.cert` | 1,188,752 | `18e23effd5d93798ed8073779d55dced3d38a608b6a24a179b7f8b20433e1b1c` | VERIFIED (527.58 s) |
| `AB(5,9) <= 7` | `results/ab_5_9/ab_5_9_upper_d7.strategy.cert` | 516,021 | `87c438656bedecace12774afb841dcc644dee62274502734c18f7e83b4e9f568` | VERIFIED (0.064 s) |
| `AB(5,9) >= 7` | `results/ab_5_9/ab_5_9_lower_d6.refute.cert` | 1,706,042 | `a06394e425d6250ba5635130a654d2b1edad30dd6fecc8b078ca733fb26f7fab` | VERIFIED (105.76 s) |
| `AB(5,10) <= 7` | `results/ab_5_10/ab_5_10_upper_d7.strategy.cert` | 933,492 | `a902c96b2355f4a968aa5da6d859ce0d5e0320b9415ffe8c21e4ad892102d705` | VERIFIED (0.361 s) |
| `AB(5,10) <= 8` | `results/ab_5_10/ab_5_10_upper_d8.strategy.cert` | 1,109,486 | `4736c6351c9bc1b07370d61c360103aba5e1d3bd04917d6577e152ae09055d97` | VERIFIED (0.058 s) |
| `AB(5,10) >= 7` | `results/ab_5_10/ab_5_10_lower_d6.refute.cert` | 632,355 | `7789b9ffb25a4d18f98b9878889ba0eff9eece4755a84d5c6eb38b2cc855d0ab` | VERIFIED (0.826 s) |
| `AB(5,11) <= 8` | `results/ab_5_11/ab_5_11_upper_d8.strategy.cert` | 2,063,866 | `a8c68694da283b9c7e2327f126154ef4840bc1f9b6daa9338b996dbcd03328a5` | VERIFIED (0.123 s) |
| `AB(5,11) >= 7` | `results/ab_5_11/ab_5_11_lower_d6.refute.cert` | 755 | `d488d6bf439e8c7a88c91e50eac8351bf25695cb55a8a32c6b46b5fb514271f5` | VERIFIED (2.471 s) |
