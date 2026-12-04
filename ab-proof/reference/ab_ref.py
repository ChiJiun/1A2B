#!/usr/bin/env python3
"""
Independent textbook reference implementation of Generalized AB(p, c) without repetition.

Uses only Python standard library (`itertools`, `collections`) with direct mathematical
definitions from the problem specification — completely independent of the Rust codebase.
"""
import itertools
import json
import sys
from collections import Counter
from typing import Dict, List, Optional, Tuple

Code = Tuple[int, ...]
Feedback = Tuple[int, int]


def enumerate_codes(p: int, c: int) -> List[Code]:
    assert 1 <= p <= c
    return list(itertools.permutations(range(c), p))


def feedback(g: Code, s: Code) -> Feedback:
    a = sum(1 for x, y in zip(g, s) if x == y)
    common = len(set(g) & set(s))
    return (a, common - a)


def partition(g: Code, candidates: List[Code]) -> Dict[Feedback, List[Code]]:
    buckets: Dict[Feedback, List[Code]] = {}
    for s in candidates:
        fb = feedback(g, s)
        buckets.setdefault(fb, []).append(s)
    return buckets


def exact_solve_small(p: int, c: int, max_depth: int) -> Tuple[bool, Optional[int]]:
    """
    Independent brute-force exact feasibility solver for small AB(p, c) instances.
    Returns (solvable, best_first_guess_idx_if_solvable).
    """
    codes = enumerate_codes(p, c)
    n = len(codes)
    # Precompute feedback table for small n
    fb_table = [[feedback(g, s) for s in codes] for g in codes]
    term = (p, 0)
    memo: Dict[Tuple[Tuple[int, ...], int], bool] = {}

    def solve(cands: Tuple[int, ...], depth: int) -> bool:
        if not cands:
            return True
        if depth == 0:
            return False
        if depth == 1:
            return len(cands) <= 1
        key = (cands, depth)
        if key in memo:
            return memo[key]
        # At root (all codes), by symmetry we only need g = 0
        g_iter = [0] if len(cands) == n else range(n)
        for g in g_iter:
            buckets: Dict[Feedback, List[int]] = {}
            ok = True
            for s in cands:
                fb = fb_table[g][s]
                if fb != term:
                    buckets.setdefault(fb, []).append(s)
            if depth == 2:
                if all(len(b) <= 1 for b in buckets.values()):
                    memo[key] = True
                    return True
                continue
            # Check largest buckets first
            for b in sorted(buckets.values(), key=len, reverse=True):
                if not solve(tuple(b), depth - 1):
                    ok = False
                    break
            if ok:
                memo[key] = True
                return True
        memo[key] = False
        return False

    all_ids = tuple(range(n))
    solvable = solve(all_ids, max_depth)
    return solvable, (0 if solvable else None)


def exact_ab_small(p: int, c: int) -> int:
    d = 1
    while True:
        ok, _ = exact_solve_small(p, c, d)
        if ok:
            return d
        d += 1


def summarize_game(p: int, c: int) -> dict:
    codes = enumerate_codes(p, c)
    g0 = tuple(range(p))
    parts = partition(g0, codes)
    fb_counts = {f"{a}A{b}B": len(v) for (a, b), v in sorted(parts.items())}
    return {
        "p": p,
        "c": c,
        "num_codes": len(codes),
        "num_nonterm_fb": len(parts) - 1,
        "first_guess_buckets": fb_counts,
    }


def verify_ab59_clues() -> dict:
    """Independently recompute the AB(5,9) clues from scratch."""
    p, c = 5, 9
    codes = enumerate_codes(p, c)
    g0 = (0, 1, 2, 3, 4)
    parts = partition(g0, codes)
    cands_0a3b = parts[(0, 3)]

    # Compute stabilizer orbit reps of second guesses under Stab([g0])
    # Wait: here we check ALL 15,120 guesses? Or orbit reps! Let's check orbit reps
    # AND cross-verify on a sample, or even check all 35 orbits directly using exact
    # canonicalization under S_5 (positions) x S_4 (unused symbols {5,6,7,8}).
    # Better yet: let's check ALL 15,120 guesses? Wait: 15120 * 3840 = 58M in Python (~15s),
    # whereas canonicalizing under S_5 x S_4 reduces to 35 reps in < 0.2s!
    # Let's compute exact orbit reps in Python directly to also cross-check Rust's Stabilizer!
    pos_perms = list(itertools.permutations(range(5)))
    unused = [5, 6, 7, 8]

    def canon_g2(code: Code) -> Code:
        best = None
        for rho in pos_perms:
            # rho sends old pos j to rho[j], with sigma(j) = rho[j] for j in 0..4
            out = [0] * 5
            next_u = 0
            # Scan output positions k = 0..4; find j with rho[j] == k
            # Equivalently iterate j in rho_inv order:
            rho_inv = [0] * 5
            for j, rk in enumerate(rho):
                rho_inv[rk] = j
            for k in range(5):
                sym = code[rho_inv[k]]
                if sym < 5:
                    out[k] = rho[sym]
                else:
                    out[k] = unused[next_u]
                    next_u += 1
            t = tuple(out)
            if best is None or t < best:
                best = t
        return best

    orbit_counts = Counter(canon_g2(code) for code in codes)
    reps = sorted(orbit_counts.keys())

    best_worst = len(cands_0a3b) + 1
    best_reps = []
    for g2 in reps:
        sub = partition(g2, cands_0a3b)
        worst = max((len(v) for fb, v in sub.items() if fb != (5, 0)), default=0)
        if worst < best_worst:
            best_worst = worst
            best_reps = [g2]
        elif worst == best_worst:
            best_reps.append(g2)

    return {
        "num_codes": len(codes),
        "0A3B_count": len(cands_0a3b),
        "num_g2_orbits": len(reps),
        "sum_orbit_sizes": sum(orbit_counts.values()),
        "best_g2_worst_bucket_on_0A3B": best_worst,
        "best_g2_reps": [list(r) for r in best_reps],
    }


def main():
    cmd = sys.argv[1] if len(sys.argv) > 1 else "summary"
    if cmd == "summary":
        pairs = [(2, 3), (2, 4), (3, 3), (3, 4), (3, 5), (4, 5), (4, 6),
                 (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10)]
        out = [summarize_game(p, c) for p, c in pairs]
        print(json.dumps(out, indent=2))
    elif cmd == "ab59_clues":
        print(json.dumps(verify_ab59_clues(), indent=2))
    elif cmd == "small_exact":
        cases = [(1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4)]
        out = []
        for p, c in cases:
            val = exact_ab_small(p, c)
            out.append({"p": p, "c": c, "num_codes": len(enumerate_codes(p, c)), "exact_ab": val})
        print(json.dumps(out, indent=2))
    else:
        print(f"Unknown command: {cmd}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
