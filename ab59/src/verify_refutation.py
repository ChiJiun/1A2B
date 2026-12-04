#!/usr/bin/env python3
"""Independent checker (numpy) for a refutation log produced by solver2:
   claim: class(12345,(A,B)) cannot be finished within 5 further guesses.
usage: python3 verify_refutation.py CERTFILE A B
Everything (codes, feedback, symmetry group, capacities m2/m3/M(4)) is recomputed here from the definitions.
The log only supplies, per second guess g2, the witness cell r2 and, per third guess g3, a witness cell r3."""
import sys, itertools, time
import numpy as np
t0 = time.time()
cert, cA, cB = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
codes = np.array(list(itertools.permutations(range(1, 10), 5)), dtype=np.int64)
N = len(codes); assert N == 15120
WIN = 5 * 6
def name(i): return "".join(map(str, codes[i]))
index_of = {name(i): i for i in range(N)}
def rcode(s): return int(s[0]) * 6 + int(s[2])
# feedback matrix F[g,s] = 6A+B, straight from the definition
onehot = np.zeros((N, 10), dtype=np.int16); onehot[np.arange(N)[:, None], codes] = 1
F = np.empty((N, N), dtype=np.uint8)
for lo in range(0, N, 500):
    hi = min(N, lo + 500)
    common = onehot[lo:hi] @ onehot.T
    A = (codes[lo:hi, None, :] == codes[None, :, :]).sum(axis=2)
    F[lo:hi] = (A * 6 + (common - A)).astype(np.uint8)
assert (F == F.T).all() and (np.diag(F) == WIN).all()
resp = sorted(set(F[0].tolist())); assert len(resp) == 19
print(f"feedback matrix built, 19 responses  [{time.time()-t0:.0f}s]", flush=True)
# Stab(12345): position permutation pi with the induced relabelling of symbols 1..5, any permutation of symbols 6..9
keytab = np.full(100000, -1, dtype=np.int64); keys = codes @ np.array([10000, 1000, 100, 10, 1]); keytab[keys] = np.arange(N)
perms = []
for pi in itertools.permutations(range(5)):
    for tau in itertools.permutations(range(4)):
        symmap = np.zeros(10, dtype=np.int64)
        for s in range(1, 6): symmap[s] = pi[s - 1] + 1
        for s in range(6, 10): symmap[s] = 6 + tau[s - 6]
        new = np.empty_like(codes)
        for i in range(5): new[:, pi[i]] = symmap[codes[:, i]]
        p = keytab[new @ np.array([10000, 1000, 100, 10, 1])]
        assert p[0] == 0
        perms.append(p.astype(np.uint16))
perms = np.array(perms); assert perms.shape == (2880, N)
rng = np.random.default_rng(1)
a = rng.integers(0, N, 4000); b = rng.integers(0, N, 4000)
assert (F[perms[:, a].astype(np.int64), perms[:, b].astype(np.int64)] == F[a, b][None, :]).all()   # all 2880 maps preserve feedback (sampled pairs)
for e in rng.integers(0, 2880, 3):                                                                    # and three of them on all pairs
    p = perms[e].astype(np.int64); assert (F[p][:, p] == F).all()
reps2 = [g for g in range(N) if perms[:, g].min() == g]
print(f"Stab(12345) has {len(perms)} elements, {len(reps2)} orbits of second guesses  [{time.time()-t0:.0f}s]", flush=True)
ONE = np.uint64(1)
def maxdistinct(S):
    """max over all 15120 guesses of the number of distinct responses inside S"""
    if len(S) <= 1: return len(S)
    acc = np.zeros(N, dtype=np.uint64)
    for lo in range(0, len(S), 256):
        acc |= np.bitwise_or.reduce(np.left_shift(ONE, F[S[lo:lo + 256]].astype(np.uint64)), axis=0)
    return int(np.bitwise_count(acc).max())
cls = {r: np.flatnonzero(F[0] == r) for r in resp}
m2 = np.zeros(36, dtype=np.int64); m3 = np.zeros(36, dtype=np.int64); m2[WIN] = m3[WIN] = 1
for r in resp:
    if r == WIN: continue
    S = cls[r]; m2[r] = maxdistinct(S); best = 0
    for g in reps2:
        row = F[g, S]; tot = 0
        for q in resp:
            cell = S[row == q]
            tot += len(cell) if q == WIN else maxdistinct(cell)
        best = max(best, tot)
    m3[r] = best
M3 = 1 + sum(int(m2[r]) for r in resp if r != WIN); M4 = 1 + sum(int(m3[r]) for r in resp if r != WIN)
print("m2:", {f"{r//6}A{r%6}B": int(m2[r]) for r in resp if r != WIN})
print("m3:", {f"{r//6}A{r%6}B": int(m3[r]) for r in resp if r != WIN})
print(f"M(3)={M3}  M(4)={M4}  [{time.time()-t0:.0f}s]", flush=True)
def solvable2(S): return len(S) <= 1 or (len(S) <= 19 and maxdistinct(S) == len(S))
base = np.arange(N, dtype=np.int64) * 36
def solvable3(S):
    if len(S) <= 1 or solvable2(S): return True
    cnt = np.bincount((F[S].astype(np.int64) + base[None, :]).ravel(), minlength=N * 36).reshape(N, 36)
    for g in np.flatnonzero((cnt <= m2[None, :]).all(axis=1)):          # guesses passing the exact size caps
        row = F[g, S]
        if all(solvable2(S[row == q]) for q in resp if q != WIN): return True
    return False
# parse log
blocks = []; cur = None
for line in open(cert):
    if line.startswith("#"): continue
    f = line.split()
    if f[0] == "G2": cur = dict(g2=index_of[f[1]], r2=rcode(f[5]), size=int(f[7]), lines=[], status=None)
    elif f[0] == "END": cur["status"] = f[3]; blocks.append(cur); cur = None
    else: cur["lines"].append((index_of[f[0]], rcode(f[1]), f[2]))
S1 = cls[cA * 6 + cB]
covered2 = np.zeros(N, dtype=bool); nS = nD = 0
for bl in blocks:
    if bl["status"] != "REFUTED": continue
    g2 = bl["g2"]; B2 = S1[F[g2, S1] == bl["r2"]]; assert len(B2) == bl["size"]
    sub = perms[perms[:, g2] == g2]                                   # Stab(12345, g2); it fixes B2 setwise
    listed = np.array([g for g, _, _ in bl["lines"]])
    cov = np.zeros(N, dtype=bool); cov[sub[:, listed].ravel()] = True
    assert cov.all(), "third guesses in the log do not cover all orbits"
    for g3, r3, kind in bl["lines"]:
        B3 = B2[F[g3, B2] == r3]
        if kind == "S": assert len(B3) > m3[r3]; nS += 1
        else: assert not solvable3(B3); nD += 1
    covered2[perms[:, g2]] = True
    print(f"g2={name(g2)}: cell {bl['r2']//6}A{bl['r2']%6}B ({len(B2)}) refuted for all {len(listed)} third-guess orbits (|Stab|={len(sub)})  [{time.time()-t0:.0f}s]", flush=True)
nsize = 0
for g in reps2:
    if covered2[g]: continue
    cnt = np.bincount(F[g, S1], minlength=36)
    assert any(cnt[q] > min(M4, len(cls[q])) for q in resp if q != WIN), f"second guess {name(g)} not covered"
    covered2[perms[:, g]] = True; nsize += 1
assert covered2.all()
print(f"VERIFIED: class {cA}A{cB}B ({len(S1)} codes) of first guess 12345 cannot be finished within 5 further guesses.")
print(f"  second-guess orbits: {len(reps2)} ({nsize} by |cell|>M(4), {len(reps2)-nsize} by the log); third-guess lines checked: {nS} size-cap, {nD} exhaustive  [{time.time()-t0:.0f}s]")
