#!/usr/bin/env python3
"""
Standalone quantitative analysis for AB(5, 11) 7-vs-8 feasibility.
Re-implements AB(5, 11) rules from scratch, analyzes the verified depth-8 strategy
certificate, enumerates all 36 Stab([g0]) second-guess orbits, and computes
bucket-level capacity upper bounds (cap_5_ub(C(g0, r))) and 7-move bottlenecks.
"""

from collections import Counter, defaultdict
from itertools import permutations
import math
import os
import sys
import time

P = 5
C = 11

# Exact cap4_ub values from ab-solver inspect (also verified by ab-verifier):
# We also recompute exact first-guess bucket sizes from scratch.
CAP4_GLOBAL = 2472
CAP5_GLOBAL_UB = 18494
CAP4_UB_BY_FB = {
    (0, 0): 394,
    (0, 1): 1980,
    (0, 2): 2443,
    (0, 3): 2320,
    (0, 4): 970,
    (0, 5): 44,
    (1, 0): 1230,
    (1, 1): 2329,
    (1, 2): 2236,
    (1, 3): 872,
    (1, 4): 45,
    (2, 0): 1119,
    (2, 1): 1491,
    (2, 2): 540,
    (2, 3): 20,
    (3, 0): 300,
    (3, 1): 120,
    (3, 2): 10,
    (4, 0): 30,
}

CAP3_BY_FB = {
    (0, 0): 73,
    (0, 1): 196,
    (0, 2): 251,
    (0, 3): 238,
    (0, 4): 146,
    (0, 5): 19,
    (1, 0): 168,
    (1, 1): 247,
    (1, 2): 235,
    (1, 3): 142,
    (1, 4): 18,
    (2, 0): 182,
    (2, 1): 205,
    (2, 2): 125,
    (2, 3): 13,
    (3, 0): 112,
    (3, 1): 66,
    (3, 2): 9,
    (4, 0): 26,
}


def gen_all_codes():
    codes = list(permutations(range(C), P))
    code_to_id = {cd: i for i, cd in enumerate(codes)}
    masks = []
    for cd in codes:
        m = 0
        for x in cd:
            m |= 1 << x
        masks.append(m)
    return codes, code_to_id, masks


def feedback(g, s):
    a = (g[0] == s[0]) + (g[1] == s[1]) + (g[2] == s[2]) + (g[3] == s[3]) + (g[4] == s[4])
    # faster using tuple membership for small P=5
    c = 0
    for x in g:
        if x in s:
            c += 1
    return (a, c - a)


def fast_partition(g_cd, g_mask, cand_ids, codes, masks):
    """Partition cand_ids by feedback against g_cd."""
    g0, g1, g2, g3, g4 = g_cd
    buckets = defaultdict(list)
    for sid in cand_ids:
        s = codes[sid]
        a = (g0 == s[0]) + (g1 == s[1]) + (g2 == s[2]) + (g3 == s[3]) + (g4 == s[4])
        common = (g_mask & masks[sid]).bit_count()
        buckets[(a, common - a)].append(sid)
    return buckets


def fast_counts(g_cd, g_mask, cand_ids, codes, masks):
    g0, g1, g2, g3, g4 = g_cd
    cnt = Counter()
    for sid in cand_ids:
        s = codes[sid]
        a = (g0 == s[0]) + (g1 == s[1]) + (g2 == s[2]) + (g3 == s[3]) + (g4 == s[4])
        common = (g_mask & masks[sid]).bit_count()
        cnt[(a, common - a)] += 1
    return cnt


def gen_36_g2_orbits():
    """
    Generate the exact 36 Stab([g0]) orbits of second guesses for g0 = (0,1,2,3,4), C = 11.
    Each orbit corresponds to a multiset of directed cycles (len >= 1) and directed paths
    (len >= 1 vertices) summing to 5 vertices on {0,1,2,3,4}.
    Returns list of (code_tuple, label, orbit_size).
    """
    # Enumerate integer partitions of 5
    def partitions(n, max_v):
        if n == 0:
            yield []
            return
        for v in range(min(n, max_v), 0, -1):
            for rest in partitions(n - v, v):
                yield [v] + rest

    # Color each part as 'c' (cycle) or 'p' (path), avoiding duplicate multisets
    orbits_spec = set()
    for part in partitions(P, P):
        # Assign c/p to each element
        k = len(part)
        for mask in range(1 << k):
            cycs = []
            paths = []
            for i, length in enumerate(part):
                if (mask >> i) & 1:
                    cycs.append(length)
                else:
                    paths.append(length)
            orbits_spec.add((tuple(sorted(cycs, reverse=True)), tuple(sorted(paths, reverse=True))))

    assert len(orbits_spec) == 36, f"Expected 36 orbits, got {len(orbits_spec)}"

    results = []
    fact_p = math.factorial(P)
    unused_total = C - P  # 6

    for cycs, paths in sorted(orbits_spec):
        # Build representative code
        cd = [None] * P
        pos = 0
        next_unused = P
        # Cycles: v_0 -> v_1 -> ... -> v_{L-1} -> v_0
        for L in cycs:
            verts = list(range(pos, pos + L))
            for i in range(L):
                cd[verts[i]] = verts[(i + 1) % L]
            pos += L
        # Paths: v_0 -> v_1 -> ... -> v_{L-1} -> unused
        for L in paths:
            verts = list(range(pos, pos + L))
            for i in range(L - 1):
                cd[verts[i]] = verts[i + 1]
            cd[verts[L - 1]] = next_unused
            next_unused += 1
            pos += L

        # Exact orbit size under Stab([g0]) = S_5 x S_6:
        # Number of ways to label 5 vertices into these cycles & paths, times ways to pick
        # len(paths) distinct unused symbols from 6!
        # Aut of cycle of length L is L; Aut of path of length L is 1;
        # identical cycles of multiplicity m contribute m!, identical paths contribute m!.
        aut_pos = 1
        for L, m in Counter(cycs).items():
            aut_pos *= (L ** m) * math.factorial(m)
        for L, m in Counter(paths).items():
            aut_pos *= math.factorial(m)
        num_unused_used = len(paths)
        ways_unused = math.perm(unused_total, num_unused_used)
        orbit_size = (fact_p // aut_pos) * ways_unused

        c_str = "+".join(f"C{l}" for l in cycs)
        p_str = "+".join(f"P{l}" for l in paths)
        label = ",".join(x for x in [c_str, p_str] if x)
        results.append((tuple(cd), label, orbit_size))

    total_sz = sum(x[2] for x in results)
    assert total_sz == math.perm(C, P), f"Orbit size sum {total_sz} != {math.perm(C, P)}"
    return results


def parse_fb_str(s):
    a_idx = s.index("A")
    b_idx = s.index("B")
    return (int(s[:a_idx]), int(s[a_idx + 1 : b_idx]))


def fmt_fb(fb):
    return f"{fb[0]}A{fb[1]}B"


def analyze_strategy_cert(cert_path, codes, code_to_id, masks):
    print(f"=== Strategy Certificate Analysis: {cert_path} ===")
    with open(cert_path, "r", encoding="utf-8") as f:
        header = f.readline().strip()
        assert header == "AB_STRATEGY_CERT v1", f"Bad header: {header}"
        p = int(f.readline().split()[1])
        c = int(f.readline().split()[1])
        depth = int(f.readline().split()[1])
        num_nodes = int(f.readline().split()[1])
        assert p == P and c == C

        nodes = []
        for i in range(num_nodes):
            toks = f.readline().split()
            nid = int(toks[0])
            assert nid == i
            guess = tuple(int(x) for x in toks[1].split(","))
            nchild = int(toks[2])
            children = {}
            for tok in toks[3:]:
                fb_s, cid_s = tok.split(":")
                children[parse_fb_str(fb_s)] = int(cid_s)
            assert len(children) == nchild
            nodes.append((guess, code_to_id[guess], children))

    # Replay all 55,440 secrets
    overall_hist = Counter()
    r1_hist = defaultdict(Counter)
    r1_g2 = {}
    r1_r2_d8 = defaultdict(Counter)  # r1 -> Counter(r2 -> count of d8 secrets)
    r1_r2_sizes = defaultdict(Counter)
    r1_r2_g3 = {}
    r1_r2_r3_d8 = Counter()
    r1_r2_r3_sizes = Counter()

    root_guess, root_gid, root_children = nodes[0]
    for fb1, cid1 in root_children.items():
        r1_g2[fb1] = nodes[cid1][0]

    for sid, s in enumerate(codes):
        cur = 0
        steps = 0
        path_fbs = []
        path_guesses = []
        while True:
            steps += 1
            g, gid, children = nodes[cur]
            path_guesses.append(g)
            a = (g[0] == s[0]) + (g[1] == s[1]) + (g[2] == s[2]) + (g[3] == s[3]) + (g[4] == s[4])
            common = (masks[gid] & masks[sid]).bit_count()
            fb = (a, common - a)
            if fb == (P, 0):
                break
            path_fbs.append(fb)
            cur = children[fb]

        overall_hist[steps] += 1
        if len(path_fbs) >= 1:
            r1 = path_fbs[0]
            r1_hist[r1][steps] += 1
            if len(path_fbs) >= 2:
                r2 = path_fbs[1]
                r1_r2_sizes[r1][r2] += 1
                if steps == 8:
                    r1_r2_d8[r1][r2] += 1
                if len(path_fbs) >= 3:
                    r3 = path_fbs[2]
                    r1_r2_r3_sizes[(r1, r2, r3)] += 1
                    if steps == 8:
                        r1_r2_r3_d8[(r1, r2, r3)] += 1

    total = sum(overall_hist.values())
    avg = sum(d * cnt for d, cnt in overall_hist.items()) / total
    print(f"Root guess: {root_guess}, nodes={num_nodes}, secrets={total}, avg={avg:.4f}")
    print("Overall depth histogram:", {d: overall_hist[d] for d in range(1, depth + 1)})
    print(f"Secrets requiring depth 8: {overall_hist[8]} / {total} ({100.0 * overall_hist[8] / total:.3f}%)")

    print("\nPer-r1 breakdown (sorted by |C(g0, r1)| desc):")
    print(f"{'r1':<6} {'|S1|':>6} {'maxD':>5} {'d<=6':>6} {'d=7':>6} {'d=8':>6}  {'g2 in d8 strat'}")
    r1s_with_d8 = []
    for r1, h in sorted(r1_hist.items(), key=lambda kv: -sum(kv[1].values())):
        sz = sum(h.values())
        maxd = max(h.keys())
        dle6 = sum(v for k, v in h.items() if k <= 6)
        d7 = h[7]
        d8 = h[8]
        if d8 > 0:
            r1s_with_d8.append(r1)
        print(f"{fmt_fb(r1):<6} {sz:>6} {maxd:>5} {dle6:>6} {d7:>6} {d8:>6}  {r1_g2[r1]}")

    print(f"\nBranches with depth-8 leaves: {[fmt_fb(r) for r in r1s_with_d8]}")
    for r1 in r1s_with_d8:
        print(f"\n  Detailed (r1={fmt_fb(r1)}, g2={r1_g2[r1]}) sub-buckets containing depth-8 leaves:")
        print(f"  {'r2':<6} {'|S2|':>6} {'d8_cnt':>7} {'%d8':>7}  {'cap4_ub[r2]':>11}")
        for r2, d8c in r1_r2_d8[r1].most_common():
            s2 = r1_r2_sizes[r1][r2]
            c4 = CAP4_UB_BY_FB.get(r2, 0)
            print(f"  {fmt_fb(r2):<6} {s2:>6} {d8c:>7} {100.0*d8c/s2:>6.2f}%  {c4:>11}")

    print("\n  Top 15 (r1, r2, r3) sub-sub-buckets by depth-8 leaf count:")
    print(f"  {'(r1, r2, r3)':<22} {'|S3|':>6} {'d8_cnt':>7}")
    for key, d8c in r1_r2_r3_d8.most_common(15):
        r1, r2, r3 = key
        s3 = r1_r2_r3_sizes[key]
        print(f"  ({fmt_fb(r1)},{fmt_fb(r2)},{fmt_fb(r3)})".ljust(24) + f" {s3:>6} {d8c:>7}")


def analyze_g2_orbits_and_cap5(codes, code_to_id, masks):
    print("\n=== Second-Guess Orbit & Bucket-Level cap_5_ub Analysis ===")
    g0 = (0, 1, 2, 3, 4)
    g0_mask = masks[code_to_id[g0]]
    all_ids = list(range(len(codes)))
    g0_buckets = fast_partition(g0, g0_mask, all_ids, codes, masks)
    orbits = gen_36_g2_orbits()

    # 1. Compute sound bucket-level cap_5_ub(C(g0, r)) for all 19 non-terminal r:
    #    cap_5(C(g0, r)) <= max_{g2 in 36 orbits} [ I(g2 in C(g0, r)) + sum_{r2 != 5A0B} min(|C(g0,r) \cap C(g2,r2)|, cap4_ub[r], cap4_ub[r2]) ]
    print("\nBucket-level sound cap_5_ub(C(g0, r)) (5 moves remaining, i.e., for depth-6 refutation or depth-7 child):")
    print(f"{'r':<6} {'|C(g0,r)|':>9} {'cap4_ub':>8} {'cap5_ub_bkt':>11} {'best_g2_w':>10} {'best_g2_w / cap5_ub_bkt(r2)':>28}")
    cap5_bucket_ub = {}
    best_g2_by_r = {}
    for r in sorted(CAP4_UB_BY_FB.keys()):
        b_ids = g0_buckets[r]
        best_c5 = 0
        best_w = 10**9
        best_g2_info = None
        for g2, label, osz in orbits:
            g2_id = code_to_id[g2]
            g2_mask = masks[g2_id]
            cnt = fast_counts(g2, g2_mask, b_ids, codes, masks)
            # cap5_ub contribution
            tot = 1 if feedback(g0, g2) == r else 0
            w = 0
            w_r2 = None
            for r2, sz in cnt.items():
                if r2 == (P, 0):
                    continue
                if sz > w:
                    w = sz
                    w_r2 = r2
                tot += min(sz, CAP4_UB_BY_FB[r], CAP4_UB_BY_FB[r2])
            if tot > best_c5:
                best_c5 = tot
            if w < best_w:
                best_w = w
                best_g2_info = (g2, label, w, w_r2, cnt)
        cap5_bucket_ub[r] = min(best_c5, len(b_ids), CAP5_GLOBAL_UB)
        best_g2_by_r[r] = best_g2_info

    for r in sorted(CAP4_UB_BY_FB.keys(), key=lambda x: -len(g0_buckets[x])):
        b_len = len(g0_buckets[r])
        g2, label, w, w_r2, _ = best_g2_by_r[r]
        c5_r2 = cap5_bucket_ub[w_r2]
        print(
            f"{fmt_fb(r):<6} {b_len:>9} {CAP4_UB_BY_FB[r]:>8} {cap5_bucket_ub[r]:>11} "
            f"{w:>10}  ({fmt_fb(w_r2)}: {w}/{c5_r2} = {w/c5_r2:.3f})"
        )

    cap6_global_ub = 1 + sum(cap5_bucket_ub.values())
    print(f"\nSound cap_6_ub(X) = 1 + sum_r cap_5_ub(C(g0, r)) = {cap6_global_ub} (vs N = {len(codes)})")

    # 2. Full 36-orbit table for r1 = 0A2B (size 15,600)
    r1 = (0, 2)
    b_0a2b = g0_buckets[r1]
    print(f"\n=== All 36 g2 Orbits on r1 = 0A2B (|S1| = {len(b_0a2b)}) ===")
    rows = []
    for g2, label, osz in orbits:
        g2_id = code_to_id[g2]
        g2_mask = masks[g2_id]
        cnt = fast_counts(g2, g2_mask, b_0a2b, codes, masks)
        nt_items = [(r2, sz) for r2, sz in cnt.items() if r2 != (P, 0)]
        nt_items.sort(key=lambda kv: -kv[1])
        worst_r2, worst_sz = nt_items[0]
        sec_r2, sec_sz = nt_items[1] if len(nt_items) > 1 else ((0, 0), 0)
        # How many buckets exceed cap_4 = 2472 or cap4_ub[r2]?
        over_cap4 = sum(1 for r2, sz in nt_items if sz > min(CAP4_UB_BY_FB[r1], CAP4_UB_BY_FB[r2]))
        # Max ratio sz / cap5_bucket_ub[r2]
        max_r5, max_r5_fb = max(((sz / cap5_bucket_ub[r2], r2) for r2, sz in nt_items), key=lambda x: x[0])
        # Sum of squares (lower = more balanced)
        sum_sq = sum(sz * sz for _, sz in nt_items)
        # Bucket-level cap5_ub for this g2 on 0A2B
        c5_g2 = (1 if feedback(g0, g2) == r1 else 0) + sum(
            min(sz, CAP4_UB_BY_FB[r1], CAP4_UB_BY_FB[r2]) for r2, sz in nt_items
        )
        rows.append((worst_sz, sum_sq, g2, label, osz, worst_r2, sec_r2, sec_sz, over_cap4, max_r5, max_r5_fb, c5_g2, nt_items))

    rows.sort(key=lambda x: (x[0], x[1]))
    print(
        f"{'Rk':>2} {'g2':<13} {'type':<14} {'orbSz':>5} {'worst':>5} {'w_r2':<5} "
        f"{'2nd':>5} {'2_r2':<5} {'>c4':>3} {'max(sz/c5b)':>14} {'c5(g2)':>6} {'sum_sq/1e6':>10}"
    )
    for idx, row in enumerate(rows, 1):
        worst_sz, sum_sq, g2, label, osz, worst_r2, sec_r2, sec_sz, over_cap4, max_r5, max_r5_fb, c5_g2, _ = row
        g2_s = ",".join(str(x) for x in g2)
        print(
            f"{idx:>2} {g2_s:<13} {label:<14} {osz:>5} {worst_sz:>5} {fmt_fb(worst_r2):<5} "
            f"{sec_sz:>5} {fmt_fb(sec_r2):<5} {over_cap4:>3} {max_r5:>6.3f}({fmt_fb(max_r5_fb)}) {c5_g2:>6} {sum_sq/1e6:>10.2f}"
        )

    # 3. For the top 3 minimax g2 orbits on 0A2B, inspect their full sub-bucket distribution AND
    #    check what 3rd guess g3 achieves on the worst bucket S2!
    print("\n=== Depth-3 Split Preview on Top-3 g2 Orbits for r1 = 0A2B ===")
    for idx in range(3):
        worst_sz, sum_sq, g2, label, osz, worst_r2, sec_r2, sec_sz, over_cap4, max_r5, max_r5_fb, c5_g2, nt_items = rows[idx]
        g2_mask = masks[code_to_id[g2]]
        s2_buckets = fast_partition(g2, g2_mask, b_0a2b, codes, masks)
        s2_ids = s2_buckets[worst_r2]
        print(f"\nRank {idx+1}: g2={g2} ({label}), worst bucket r2={fmt_fb(worst_r2)} has |S2|={len(s2_ids)} (5 moves left for d=7)")
        print("  Top-5 r2 buckets:", [(fmt_fb(r2), sz) for r2, sz in nt_items[:5]])
        # Quick sample of 200 diverse g3 candidates (including the 36 g2 orbits + random-stride codes)
        best_g3_w = 10**9
        best_g3 = None
        best_g3_r3 = None
        best_g3_ratio = 1e9
        best_g3_ratio_info = None
        sample_g3s = [o[0] for o in orbits] + [codes[i] for i in range(0, len(codes), 277)]
        for g3 in sample_g3s:
            g3_mask = masks[code_to_id[g3]]
            c3 = fast_counts(g3, g3_mask, s2_ids, codes, masks)
            nt3 = [(r3, sz) for r3, sz in c3.items() if r3 != (P, 0)]
            w3_r3, w3 = max(nt3, key=lambda kv: kv[1])
            # ratio against min(cap4_ub[r1], cap4_ub[r2], cap4_ub[r3]) — 4 moves left after g3!
            max_rat, rat_r3 = max(
                ((sz / min(CAP4_UB_BY_FB[r1], CAP4_UB_BY_FB[worst_r2], CAP4_UB_BY_FB[r3]), r3) for r3, sz in nt3),
                key=lambda x: x[0],
            )
            if w3 < best_g3_w:
                best_g3_w = w3
                best_g3 = g3
                best_g3_r3 = w3_r3
            if max_rat < best_g3_ratio:
                best_g3_ratio = max_rat
                best_g3_ratio_info = (g3, w3, max_rat, rat_r3)
        print(
            f"  Sampled {len(sample_g3s)} g3 candidates on |S2|={len(s2_ids)}:"
            f" best minimax |S3|={best_g3_w} at {fmt_fb(best_g3_r3)} (g3={best_g3})"
            f" vs cap4_ub={min(CAP4_UB_BY_FB[r1], CAP4_UB_BY_FB[worst_r2], CAP4_UB_BY_FB[best_g3_r3])}"
        )
        g3r, w3r, mrat, rr3 = best_g3_ratio_info
        print(
            f"  Best cap4-ratio g3={g3r}: worst |S3|={w3r}, max(|S3|/cap4_ub)={mrat:.3f} at {fmt_fb(rr3)}"
        )


def main():
    t0 = time.time()
    codes, code_to_id, masks = gen_all_codes()
    cert_path = os.path.join(
        os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
        "results",
        "ab_5_11",
        "ab_5_11_upper_d8.strategy.cert",
    )
    if os.path.exists(cert_path):
        analyze_strategy_cert(cert_path, codes, code_to_id, masks)
    else:
        print(f"Strategy cert not found at {cert_path}")
    analyze_g2_orbits_and_cap5(codes, code_to_id, masks)
    print(f"\nAnalysis completed in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
