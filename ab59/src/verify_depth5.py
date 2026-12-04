#!/usr/bin/env python3
"""Self-contained proof check: AB(5,9) >= 6  (no strategy wins every game within 5 guesses).
Only fact computed: for each response r, m2(r) = max over all 15120 guesses g' of the number of distinct
responses g' produces inside the class C(12345, r).  Then
   M(2) = 19, M(3) = 1 + sum_r m2(r), M(4) <= 1 + sum_r min(|C_r|, M(3)), M(5) <= 1 + sum_r min(|C_r|, M(4)bound)
and 15120 > M(5) bound.  (M(k) = largest candidate set that any strategy can finish within k guesses.)"""
import itertools, numpy as np
codes = np.array(list(itertools.permutations(range(1, 10), 5)), dtype=np.int64); N = len(codes)
onehot = np.zeros((N, 10), dtype=np.int16); onehot[np.arange(N)[:, None], codes] = 1
def feedback_rows(rows):                      # responses of all N guesses against the secrets `rows`, as 6A+B
    common = onehot @ onehot[rows].T
    A = (codes[:, None, :] == codes[rows][None, :, :]).sum(axis=2)
    return (A * 6 + (common - A)).astype(np.int64)
f0 = feedback_rows(np.array([0]))[:, 0]      # responses against 12345 (feedback is symmetric)
resp = sorted(set(f0.tolist())); WIN = 30
assert len(resp) == 19 and N == 15120
size = {r: int((f0 == r).sum()) for r in resp}
m2 = {}
for r in resp:
    if r == WIN: continue
    S = np.flatnonzero(f0 == r); seen = np.zeros(N, dtype=np.uint64)
    for lo in range(0, len(S), 200):
        seen |= np.bitwise_or.reduce(np.left_shift(np.uint64(1), feedback_rows(S[lo:lo + 200]).astype(np.uint64)), axis=1)
    m2[r] = int(np.bitwise_count(seen).max())
M3 = 1 + sum(m2.values())
M4 = 1 + sum(min(size[r], M3) for r in m2)
M5 = 1 + sum(min(size[r], M4) for r in m2)
print("class sizes:", {f"{r//6}A{r%6}B": size[r] for r in resp})
print("m2:", {f"{r//6}A{r%6}B": m2[r] for r in m2})
print(f"M(2)=19  M(3)={M3}  M(4)<={M4}  M(5)<={M5}  |X|={N}")
assert N > M5 and size[3] > M4
print("VERIFIED: 15120 > M(5) bound, and already |C(12345,0A3B)| = 3840 > M(4) bound  =>  AB(5,9) >= 6")
