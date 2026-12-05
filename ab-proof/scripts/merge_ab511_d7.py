#!/usr/bin/env python3
"""
Extract depth-<=7 branch subtrees from ab_5_11_upper_d8.strategy.cert, validate
individual r1 branch certificates, and merge all 19 solved r1 branch subtrees
into a single complete AB_STRATEGY_CERT v1 for AB(5, 11) depth 7.
"""

import argparse
from collections import Counter
import hashlib
from itertools import permutations
import os
import sys

P = 5
C = 11
ROOT_GUESS = (0, 1, 2, 3, 4)


def attainable_nonterm_fbs(p=P, c=C):
    min_common = max(0, 2 * p - c)
    out = []
    for a in range(p + 1):
        for b in range(p - a + 1):
            if a + b < min_common:
                continue
            if a == p - 1 and b == 1:
                continue
            if a == p - 1 and b == 0 and p == c:
                continue
            if a == p and b == 0:
                continue
            out.append((a, b))
    return out


def fmt_fb(fb):
    return f"{fb[0]}A{fb[1]}B"


def parse_fb(s):
    a_idx = s.index("A")
    b_idx = s.index("B")
    return (int(s[:a_idx]), int(s[a_idx + 1 : b_idx]))


def read_strategy_cert(path):
    with open(path, "r", encoding="utf-8") as f:
        lines = [ln.strip() for ln in f if ln.strip()]
    assert lines[0] == "AB_STRATEGY_CERT v1", f"Bad header in {path}: {lines[0]}"
    p = int(lines[1].split()[1])
    c = int(lines[2].split()[1])
    depth = int(lines[3].split()[1])
    num_nodes = int(lines[4].split()[1])
    assert lines[-1] == "END", f"Missing END in {path}"
    assert len(lines) == 5 + num_nodes + 1, f"Node count mismatch in {path}"

    nodes = []
    for i in range(num_nodes):
        toks = lines[5 + i].split()
        nid = int(toks[0])
        assert nid == i, f"Expected node id {i}, got {nid} in {path}"
        guess = tuple(int(x) for x in toks[1].split(","))
        nchild = int(toks[2])
        children = []
        for tok in toks[3:]:
            fb_s, cid_s = tok.split(":")
            children.append((parse_fb(fb_s), int(cid_s)))
        assert len(children) == nchild, f"nchild mismatch at node {i} in {path}"
        nodes.append((guess, children))
    return p, c, depth, nodes


def subtree_max_depth(nodes, root_id):
    memo = {}

    def dfs(u):
        if u in memo:
            return memo[u]
        _, ch = nodes[u]
        if not ch:
            memo[u] = 1
        else:
            memo[u] = 1 + max(dfs(v) for _, v in ch)
        return memo[u]

    return dfs(root_id)


def extract_subtree(nodes, root_id):
    """Flatten subtree rooted at root_id in pre-order (0..K-1)."""
    out = []

    def dfs(u):
        new_id = len(out)
        guess, ch = nodes[u]
        out.append([guess, []])
        new_ch = []
        for fb, v in ch:
            cv = dfs(v)
            new_ch.append((fb, cv))
        new_ch.sort(key=lambda kv: kv[0])
        out[new_id][1] = new_ch
        return new_id

    dfs(root_id)
    return [(g, ch) for g, ch in out]


def write_strategy_cert(path, p, c, depth, nodes):
    buf = [
        "AB_STRATEGY_CERT v1",
        f"P {p}",
        f"C {c}",
        f"DEPTH {depth}",
        f"NODES {len(nodes)}",
    ]
    for i, (guess, children) in enumerate(nodes):
        g_s = ",".join(str(x) for x in guess)
        if children:
            ch_s = " ".join(f"{fmt_fb(fb)}:{cid}" for fb, cid in children)
            buf.append(f"{i} {g_s} {len(children)} {ch_s}")
        else:
            buf.append(f"{i} {g_s} 0")
    buf.append("END")
    data = ("\n".join(buf) + "\n").encode("utf-8")
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    with open(path, "wb") as f:
        f.write(data)
    return len(nodes), hashlib.sha256(data).hexdigest()


def cmd_extract_from_d8(args):
    p, c, depth, nodes = read_strategy_cert(args.d8_cert)
    assert (p, c) == (P, C), f"Expected AB(5,11), got AB({p},{c})"
    root_guess, root_children = nodes[0]
    assert root_guess == ROOT_GUESS, f"Expected root {ROOT_GUESS}, got {root_guess}"
    os.makedirs(args.branches_dir, exist_ok=True)

    extracted = []
    skipped = []
    need_solve = []
    for fb, cid in sorted(root_children, key=lambda kv: kv[0]):
        sub_d = subtree_max_depth(nodes, cid)
        fb_s = fmt_fb(fb)
        out_path = os.path.join(args.branches_dir, f"branch_r1_{fb_s}_d{args.target_depth}.strategy.cert")
        if sub_d <= args.target_depth - 1:
            if os.path.exists(out_path) and not args.overwrite:
                skipped.append((fb_s, sub_d))
            else:
                sub_nodes = extract_subtree(nodes, cid)
                n_cnt, sha = write_strategy_cert(out_path, p, c, args.target_depth - 1, sub_nodes)
                extracted.append((fb_s, sub_d, n_cnt, sha[:12]))
        else:
            need_solve.append((fb_s, sub_d))

    print(f"Extracted {len(extracted)} branches (max_total_depth <= {args.target_depth}):")
    for fb_s, sub_d, n_cnt, sha in extracted:
        print(f"  {fb_s:<5} sub_d={sub_d} nodes={n_cnt:>6} sha={sha}")
    if skipped:
        print(f"Skipped {len(skipped)} already-existing branches: {[x[0] for x in skipped]}")
    print(f"Remaining branches needing depth-{args.target_depth} solve ({len(need_solve)}): {[x[0] for x in need_solve]}")


def replay_branch(nodes, r1_fb, secrets, masks, code_to_id, max_sub_depth):
    hist = Counter()
    node_data = []
    for guess, ch in nodes:
        gid = code_to_id[guess]
        node_data.append((guess, masks[gid], dict(ch)))
    for sid in secrets:
        s = ALL_CODES[sid]
        s_mask = masks[sid]
        cur = 0
        steps = 0
        while True:
            steps += 1
            if steps > max_sub_depth:
                return False, f"secret {s} exceeded max_sub_depth={max_sub_depth} in branch {fmt_fb(r1_fb)}"
            g, g_mask, ch_map = node_data[cur]
            a = (g[0] == s[0]) + (g[1] == s[1]) + (g[2] == s[2]) + (g[3] == s[3]) + (g[4] == s[4])
            common = (g_mask & s_mask).bit_count()
            fb = (a, common - a)
            if fb == (P, 0):
                if g != s:
                    return False, f"win feedback mismatch g={g} s={s}"
                break
            if fb not in ch_map:
                return False, f"missing edge {fmt_fb(fb)} at node {cur} for secret {s}"
            cur = ch_map[fb]
        hist[steps + 1] += 1  # +1 for root guess g0
    return True, hist


ALL_CODES = None


def cmd_merge(args):
    global ALL_CODES
    ALL_CODES = list(permutations(range(C), P))
    code_to_id = {cd: i for i, cd in enumerate(ALL_CODES)}
    masks = []
    for cd in ALL_CODES:
        m = 0
        for x in cd:
            m |= 1 << x
        masks.append(m)

    g0_mask = masks[code_to_id[ROOT_GUESS]]
    buckets = {fb: [] for fb in attainable_nonterm_fbs(P, C)}
    for sid, s in enumerate(ALL_CODES):
        a = (0 == s[0]) + (1 == s[1]) + (2 == s[2]) + (3 == s[3]) + (4 == s[4])
        common = (g0_mask & masks[sid]).bit_count()
        fb = (a, common - a)
        if fb != (P, 0):
            buckets[fb].append(sid)

    fbs = attainable_nonterm_fbs(P, C)
    present = {}
    missing = []
    total_hist = Counter()
    total_hist[1] = 1  # root guess itself

    for fb in fbs:
        fb_s = fmt_fb(fb)
        path = os.path.join(args.branches_dir, f"branch_r1_{fb_s}_d{args.target_depth}.strategy.cert")
        if not os.path.exists(path):
            missing.append(fb_s)
            continue
        p, c, sub_d, nodes = read_strategy_cert(path)
        assert (p, c) == (P, C), f"Bad params in {path}"
        actual_sub_d = subtree_max_depth(nodes, 0)
        assert actual_sub_d <= args.target_depth - 1, (
            f"Branch {fb_s} has subtree depth {actual_sub_d} > {args.target_depth - 1}"
        )
        ok, res = replay_branch(nodes, fb, buckets[fb], masks, code_to_id, args.target_depth - 1)
        if not ok:
            print(f"ERROR verifying branch {fb_s}: {res}", file=sys.stderr)
            sys.exit(1)
        present[fb] = (nodes, actual_sub_d, res)
        total_hist.update(res)
        print(
            f"  [OK] r1={fb_s:<5} |S1|={len(buckets[fb]):>5} g2={','.join(map(str, nodes[0][0])):<11} "
            f"nodes={len(nodes):>5} max_total_d={max(res.keys())}"
        )

    print(f"\nBranches verified: {len(present)}/{len(fbs)}")
    if missing:
        print(f"Missing branches ({len(missing)}): {missing}")
        if args.require_complete:
            sys.exit(2)
        return

    # Stitch all 19 branches into a single root strategy tree
    merged_nodes = [(ROOT_GUESS, [])]
    root_children = []
    for fb in fbs:
        sub_nodes, _, _ = present[fb]
        offset = len(merged_nodes)
        root_children.append((fb, offset))
        for guess, ch in sub_nodes:
            shifted_ch = [(cfb, cid + offset) for cfb, cid in ch]
            merged_nodes.append((guess, shifted_ch))
    merged_nodes[0] = (ROOT_GUESS, root_children)

    n_cnt, sha = write_strategy_cert(args.out, P, C, args.target_depth, merged_nodes)
    tot_secrets = sum(total_hist.values())
    avg = sum(d * cnt for d, cnt in total_hist.items()) / tot_secrets
    print(f"\nMERGED COMPLETE STRATEGY: {args.out}")
    print(f"  NODES   : {n_cnt}")
    print(f"  SECRETS : {tot_secrets} (expected {len(ALL_CODES)})")
    print(f"  MAX_D   : {max(total_hist.keys())}")
    print(f"  AVG     : {avg:.4f}")
    print(f"  HIST    : {dict(sorted(total_hist.items()))}")
    print(f"  SHA256  : {sha}")


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_ext = sub.add_parser("extract-from-d8")
    p_ext.add_argument(
        "--d8-cert",
        default=os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "results",
            "ab_5_11",
            "ab_5_11_upper_d8.strategy.cert",
        ),
    )
    p_ext.add_argument(
        "--branches-dir",
        default=os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "results",
            "ab_5_11",
            "branches",
        ),
    )
    p_ext.add_argument("--target-depth", type=int, default=7)
    p_ext.add_argument("--overwrite", action="store_true")

    p_mrg = sub.add_parser("merge")
    p_mrg.add_argument(
        "--branches-dir",
        default=os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "results",
            "ab_5_11",
            "branches",
        ),
    )
    p_mrg.add_argument(
        "--out",
        default=os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "results",
            "ab_5_11",
            "ab_5_11_upper_d7.strategy.cert",
        ),
    )
    p_mrg.add_argument("--target-depth", type=int, default=7)
    p_mrg.add_argument("--require-complete", action="store_true")

    args = ap.parse_args()
    if args.cmd == "extract-from-d8":
        cmd_extract_from_d8(args)
    elif args.cmd == "merge":
        cmd_merge(args)


if __name__ == "__main__":
    main()
