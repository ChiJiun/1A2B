#!/usr/bin/env python3
"""Independent checker (numpy) for a refutation log written by `abpc class A B K 0 0 ...`, K = 5 (default) or 4:
   claim: in AB(p,c), the class C(g1,(A,B)) of the first guess g1=(1,..,p) cannot be finished within K further guesses.
usage: python3 verify_refutation.py P C CERTFILE A B [K]
With K further guesses the cell of the second guess has K-1 left and the cell of the third guess has K-2 left, so
  K=5: S means |cell3| > m3(r3), D means cell3 is not solvable in 3, an uncovered second guess needs a cell > M(4);
  K=4: S means |cell3| > m2(r3), D means cell3 is not solvable in 2, an uncovered second guess needs a cell > m3(r2).
Codes, feedback, the symmetry group, the capacities m2, m3, M(4) and every unsolvability claim are recomputed
here from the definitions; the log only supplies witnesses (which cell of each 2nd and 3rd guess to look at)."""
import sys, itertools, time
import numpy as np
t0 = time.time()
P, C, cert, cA, cB = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
K = int(sys.argv[6]) if len(sys.argv) > 6 else 5
assert K in (4, 5)
codes = np.array(list(itertools.permutations(range(1, C + 1), P)), dtype=np.int64); N = len(codes)
WIN = P * (P + 1)
def sym(ch): return int(ch) if ch.isdigit() else ord(ch) - ord('A') + 10
def name(i): return "".join(str(x) if x < 10 else chr(ord('A') + x - 10) for x in codes[i])
pw = (C + 1) ** np.arange(P - 1, -1, -1); keytab = np.full((C + 1) ** P, -1, dtype=np.int64); keytab[codes @ pw] = np.arange(N)
def index_of(s): return int(keytab[int(np.array([sym(ch) for ch in s]) @ pw)])
def rcode(s): return int(s[0]) * (P + 1) + int(s[2])
onehot = np.zeros((N, C + 1), dtype=np.int16); onehot[np.arange(N)[:, None], codes] = 1
F = np.empty((N, N), dtype=np.uint8)
for lo in range(0, N, 400):
    hi = min(N, lo + 400); common = onehot[lo:hi] @ onehot.T
    A = (codes[lo:hi, None, :] == codes[None, :, :]).sum(axis=2)
    F[lo:hi] = (A * (P + 1) + (common - A)).astype(np.uint8)
assert (np.diag(F) == WIN).all()
resp = sorted(set(F[0].tolist()))
print(f"AB({P},{C}): N={N}, {len(resp)} responses  [{time.time()-t0:.0f}s]", flush=True)
# Stab(g1): position permutation pi with the induced relabelling of symbols 1..P, and any permutation of the other symbols
U = C - P
elems = [(pi, tau) for pi in itertools.permutations(range(P)) for tau in itertools.permutations(range(U))]
def perm_of(e):
    pi, tau = e; symmap = np.zeros(C + 1, dtype=np.int64)
    for s in range(1, P + 1): symmap[s] = pi[s - 1] + 1
    for s in range(P + 1, C + 1): symmap[s] = P + 1 + tau[s - P - 1]
    new = np.empty_like(codes)
    for i in range(P): new[:, pi[i]] = symmap[codes[:, i]]
    return keytab[new @ pw]
def image(e, g):
    pi, tau = e; c = codes[g]; new = [0] * P
    for i in range(P): s = int(c[i]); new[pi[i]] = pi[s - 1] + 1 if s <= P else P + 1 + tau[s - P - 1]
    return int(keytab[int(np.array(new) @ pw)])
rng = np.random.default_rng(1); a = rng.integers(0, N, 3000); b = rng.integers(0, N, 3000)
minimg = np.arange(N)
for j, e in enumerate(elems):
    p_ = perm_of(e); assert p_[0] == 0; minimg = np.minimum(minimg, p_)
    if j % 97 == 0: assert (F[p_[a], p_[b]] == F[a, b]).all()            # the maps preserve feedback (sampled)
reps2 = np.flatnonzero(minimg == np.arange(N)).tolist()
print(f"|Stab(g1)|={len(elems)}, {len(reps2)} orbits of second guesses  [{time.time()-t0:.0f}s]", flush=True)
ONE = np.uint64(1)
def maxdistinct(S):
    if len(S) <= 1: return len(S)
    acc = np.zeros(N, dtype=np.uint64)
    for lo in range(0, len(S), 128): acc |= np.bitwise_or.reduce(np.left_shift(ONE, F[S[lo:lo + 128]].astype(np.uint64)), axis=0)
    return int(np.bitwise_count(acc).max())
cls = {r: np.flatnonzero(F[0] == r) for r in resp}
NR = (P + 1) ** 2; m2 = np.zeros(NR, dtype=np.int64); m3 = np.zeros(NR, dtype=np.int64); m2[WIN] = m3[WIN] = 1
for r in resp:
    if r == WIN: continue
    S = cls[r]; m2[r] = maxdistinct(S); best = 0
    for g in reps2:
        row = F[g, S]; tot = 0
        for q in resp:
            cell = S[row == q]; tot += len(cell) if q == WIN else maxdistinct(cell)
        best = max(best, tot)
    m3[r] = best
M3 = 1 + sum(int(m2[r]) for r in resp if r != WIN); M4 = 1 + sum(int(m3[r]) for r in resp if r != WIN)
fmt = lambda r: f"{r//(P+1)}A{r%(P+1)}B"
print("m2:", {fmt(r): int(m2[r]) for r in resp if r != WIN}); print("m3:", {fmt(r): int(m3[r]) for r in resp if r != WIN})
print(f"M(3)={M3}  M(4)={M4}  [{time.time()-t0:.0f}s]", flush=True)
_c2 = {}
def solvable2(S):
    if len(S) <= 1: return True
    if len(S) > len(resp): return False
    k = S.tobytes(); v = _c2.get(k)
    if v is None: v = _c2[k] = (maxdistinct(S) == len(S))
    return v
base = np.arange(N, dtype=np.int64) * NR
def solvable3(S):
    if len(S) <= 1 or solvable2(S): return True
    cnt = np.bincount((F[S].astype(np.int64) + base[None, :]).ravel(), minlength=N * NR).reshape(N, NR)
    for g in np.flatnonzero((cnt <= m2[None, :]).all(axis=1)):
        row = F[g, S]
        if all(solvable2(S[row == q]) for q in resp if q != WIN): return True
    return False
blocks = []; cur = None
for line in open(cert):
    if line.startswith("#"): continue
    f = line.split()
    if f[0] == "G2": cur = dict(g2=index_of(f[1]), r2=rcode(f[5]), size=int(f[7]), lines=[], status=None)
    elif f[0] == "END": cur["status"] = f[3]; blocks.append(cur); cur = None
    else: cur["lines"].append((index_of(f[0]), rcode(f[1]), f[2]))
S1 = cls[cA * (P + 1) + cB]; n1 = len(S1)
covered2 = np.zeros(N, dtype=bool); cntS = cntD = cntN = 0; g2img = {}
def orbit_of(g):
    out = np.zeros(N, dtype=bool)
    for e in elems: out[image(e, g)] = True
    return out
for bl in blocks:
    if bl["status"] != "REFUTED": continue
    g2 = bl["g2"]; B2 = S1[F[g2, S1] == bl["r2"]]; assert len(B2) == bl["size"]
    sub = np.array([perm_of(e) for e in elems if image(e, g2) == g2])          # Stab(g1,g2); it fixes B2 as a set
    listed = np.array([g for g, _, _ in bl["lines"]])
    cov = np.zeros(N, dtype=bool); cov[sub[:, listed].ravel()] = True
    assert cov.all(), "third guesses in the log do not cover all orbits"
    for g3, r3, kind in bl["lines"]:
        B3 = B2[F[g3, B2] == r3]
        if kind == "S": assert len(B3) > (m3 if K == 5 else m2)[r3]; cntS += 1
        elif kind == "N": assert r3 != WIN and len(B3) == len(B2) and len(B2) >= 2; cntN += 1     # non-splitting guess: never needed (monotonicity in k)
        else: assert not (solvable3 if K == 5 else solvable2)(B3); cntD += 1
    covered2 |= orbit_of(g2)
    print(f"g2={name(g2)}: cell {fmt(bl['r2'])} ({len(B2)}) refuted for all {len(listed)} third-guess orbits (|Stab|={len(sub)})  [{time.time()-t0:.0f}s]", flush=True)
nsize = nnon = 0
for g in reps2:
    if covered2[g]: continue
    cnt = np.bincount(F[g, S1], minlength=NR)
    if any(cnt[q] == n1 for q in resp if q != WIN): nnon += 1
    else:
        cap2 = (lambda q: min(M4, len(cls[q]))) if K == 5 else (lambda q: int(m3[q]))          # capacity of a second-guess cell with K-1 guesses left
        assert any(cnt[q] > cap2(q) for q in resp if q != WIN), f"second guess {name(g)} not covered"; nsize += 1
    covered2 |= orbit_of(g)
assert covered2.all()
print(f"VERIFIED: in AB({P},{C}) the class {cA}A{cB}B ({n1} codes) of the first guess cannot be finished within {K} further guesses.")
print(f"  second-guess orbits: {len(reps2)} ({nsize} by |cell|>{"M(4)" if K == 5 else "m3"}, {nnon} non-splitting, {len(reps2)-nsize-nnon} by the log); third-guess lines checked: {cntS} size-cap, {cntN} non-splitting, {cntD} exhaustive  [{time.time()-t0:.0f}s]")
