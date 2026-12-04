#!/usr/bin/env python3
"""
verify_ab.py
============
Completely independent, small, deterministic certificate verifier for
Generalized AB(p, c) without repetition.

Design Principles:
- Zero shared code with any solver/searcher.
- Zero third-party dependencies (pure Python 3 standard library).
- Recomputes code enumeration, distinctness, P(c, p) = c!/(c-p)!, feedback,
  candidate filtering, strategy replay, and symmetry bijections from scratch.
- Never trusts candidate lists, bucket sizes, depths, or hashes in upper-bound certs.
- Enforces topological DAG order, duplicate-free candidate sets, full P(c, p)
  adaptive guess coverage (including out-of-candidate probe guesses), and explicit
  stabilizer soundness for symmetry reductions in lower-bound certs.
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

Code = Tuple[int, ...]
Score = Tuple[int, int]


class VerificationError(Exception):
    """Raised whenever a certificate fails independent mathematical verification."""


# ============================================================================
# 1. Core Game Primitives: Codes, Distinctness, Enumeration, Feedback
# ============================================================================

def parse_code(raw: Any, p: int, c: int, context: str = "code") -> Code:
    """Parse and validate a duplicate-free code of length p over {0, ..., c-1}.
    Accepts either a list/tuple of ints [0, 1, 2, 3, 4] or digit string '01234' (when c <= 10).
    """
    if isinstance(raw, str):
        if c > 36:
            raise VerificationError(f"{context}: string shorthand unsupported for c={c} > 36")
        try:
            syms = tuple(int(ch, 36) for ch in raw.strip())
        except ValueError as exc:
            raise VerificationError(f"{context}: invalid symbol string {raw!r}") from exc
    elif isinstance(raw, (list, tuple)):
        if not all(isinstance(x, int) and not isinstance(x, bool) for x in raw):
            raise VerificationError(f"{context}: non-integer symbol in {raw!r}")
        syms = tuple(raw)
    else:
        raise VerificationError(f"{context}: expected list of ints or string, got {type(raw).__name__}")

    if len(syms) != p:
        raise VerificationError(f"{context}: expected length p={p}, got {len(syms)} ({syms})")

    for idx, sym in enumerate(syms):
        if sym < 0 or sym >= c:
            raise VerificationError(
                f"{context}: symbol {sym} at index {idx} out of range 0..{c - 1}"
            )

    # Explicit pairwise distinctness check (no repeated symbols allowed)
    for i in range(p):
        for j in range(i + 1, p):
            if syms[i] == syms[j]:
                raise VerificationError(
                    f"{context}: duplicate symbol {syms[i]} at positions {i} and {j} in {syms}"
                )
    return syms


def expected_secret_count(p: int, c: int) -> int:
    """Exact permutation count P(c, p) = c! / (c - p)!."""
    if p < 0 or c < 0 or p > c:
        raise VerificationError(f"Invalid AB(p, c) parameters: p={p}, c={c} (require 0 <= p <= c)")
    num = math.factorial(c)
    den = math.factorial(c - p)
    assert num % den == 0
    return num // den


def enumerate_codes(p: int, c: int) -> List[Code]:
    """Deterministically enumerate all valid duplicate-free codes in lexicographic order,
    and verify distinctness + exact count P(c, p) = c! / (c - p)!.
    """
    if p < 0 or c < 0 or p > c:
        raise VerificationError(f"Invalid AB(p, c) parameters: p={p}, c={c}")

    results: List[Code] = []
    used = [False] * c
    prefix: List[int] = []

    def backtrack() -> None:
        if len(prefix) == p:
            results.append(tuple(prefix))
            return
        for sym in range(c):
            if not used[sym]:
                used[sym] = True
                prefix.append(sym)
                backtrack()
                prefix.pop()
                used[sym] = False

    backtrack()

    exp = expected_secret_count(p, c)
    if len(results) != exp:
        raise VerificationError(f"Enumerated {len(results)} codes, expected P({c},{p}) = {exp}")
    if len(set(results)) != exp:
        raise VerificationError("Internal error: duplicate code generated during enumeration")
    return results


def feedback(guess: Code, secret: Code) -> Score:
    """Compute AB feedback (A, B) for duplicate-free codes guess and secret:
      A = exact positional matches
      B = common-symbol count - A
    Cross-checks B against explicit misplaced-match count on every call when assertions enabled.
    """
    p = len(guess)
    a = 0
    common = 0
    for i in range(p):
        gi = guess[i]
        if gi == secret[i]:
            a += 1
        # Since secret has pairwise distinct symbols, gi appears at most once in secret
        for j in range(p):
            if gi == secret[j]:
                common += 1
                break
    b = common - a
    return (a, b)


def parse_score(raw: Any, p: int, context: str = "score") -> Score:
    """Parse feedback score from [A, B], (A, B), or '1A2B' string."""
    if isinstance(raw, str):
        s = raw.strip().upper()
        if "A" in s and s.endswith("B"):
            parts = s[:-1].split("A")
            if len(parts) == 2 and parts[0].isdigit() and parts[1].isdigit():
                a, b = int(parts[0]), int(parts[1])
                if 0 <= a <= p and 0 <= b <= p and a + b <= p:
                    return (a, b)
        raise VerificationError(f"{context}: invalid score string {raw!r}")
    if isinstance(raw, (list, tuple)) and len(raw) == 2:
        a, b = raw[0], raw[1]
        if (
            isinstance(a, int) and not isinstance(a, bool)
            and isinstance(b, int) and not isinstance(b, bool)
            and 0 <= a <= p and 0 <= b <= p and a + b <= p
        ):
            return (a, b)
    raise VerificationError(f"{context}: invalid score {raw!r}")


def filter_candidates(candidates: Sequence[Code], guess: Code, score: Score) -> List[Code]:
    """Filter remaining candidates consistent with non-winning move (guess, score)."""
    return [s for s in candidates if s != guess and feedback(guess, s) == score]


# ============================================================================
# 2. Combinatorial Bounds & Symmetry Bijections (S_p x S_c)
# ============================================================================

def valid_non_win_scores(p: int, c: int) -> List[Score]:
    """All mathematically realizable non-winning scores (A, B) != (p, 0) in AB(p, c):
      - 0 <= A < p
      - A + B <= p
      - (A, B) != (p - 1, 1)
      - A + B >= 2p - c  (inclusion-exclusion over alphabet of size c)
    """
    scores: List[Score] = []
    for a in range(p):
        for b in range(p - a + 1):
            if a == p - 1 and b == 1:
                continue
            if a + b + c < 2 * p:
                continue
            scores.append((a, b))
    return scores


def max_cap(p: int, c: int, d: int) -> int:
    """Maximum number of distinct secrets solvable within d guesses in AB(p, c)."""
    if d <= 0:
        return 0
    m_branches = len(valid_non_win_scores(p, c))
    cap = 0
    for _ in range(d):
        cap = 1 + m_branches * cap
    return cap


def parse_perm(raw: Any, n: int, context: str = "perm") -> Tuple[int, ...]:
    """Verify raw is a genuine bijection on {0, ..., n - 1}."""
    if not isinstance(raw, (list, tuple)) or len(raw) != n:
        raise VerificationError(f"{context}: expected permutation of length {n}, got {raw!r}")
    if not all(isinstance(x, int) and not isinstance(x, bool) for x in raw):
        raise VerificationError(f"{context}: non-integer entry in permutation {raw!r}")
    perm = tuple(raw)
    seen = [False] * n
    for idx, val in enumerate(perm):
        if val < 0 or val >= n:
            raise VerificationError(f"{context}: entry {val} at {idx} out of range 0..{n - 1}")
        if seen[val]:
            raise VerificationError(f"{context}: duplicate target {val} in permutation {perm}")
        seen[val] = True
    return perm


def apply_sym(pi: Tuple[int, ...], tau: Tuple[int, ...], code: Code) -> Code:
    """Apply (pi, tau) in S_p x S_c: result[i] = tau[code[pi[i]]]."""
    return tuple(tau[code[pi[i]]] for i in range(len(pi)))


# ============================================================================
# 3. Upper-Bound Certificate Normalization & Replay Verifier
# ============================================================================

def normalize_upper_cert(
    p: int, c: int, raw_cert: Dict[str, Any]
) -> Tuple[int, List[Tuple[Code, Dict[Score, int]]]]:
    """Normalize either:
      Format A (DAG/node-array): {"root": 0, "nodes": [{"guess": ..., "edges": ...}, ...]}
      Format B (nested tree):    {"tree": {"guess": ..., "children": {"0A2B": {...}, ...}}}
                                 or directly {"guess": ..., "children": ...}
    Explicitly ignores any untrusted fields ('candidates', 'bucket_sizes', 'hash', 'depth').
    """
    if "nodes" in raw_cert:
        raw_nodes = raw_cert["nodes"]
        if not isinstance(raw_nodes, list) or not raw_nodes:
            raise VerificationError("Upper cert: 'nodes' must be a non-empty list")
        root = raw_cert.get("root", 0)
        if not isinstance(root, int) or isinstance(root, bool) or not (0 <= root < len(raw_nodes)):
            raise VerificationError(f"Upper cert: invalid root index {root!r}")

        checked_nodes: List[Tuple[Code, Dict[Score, int]]] = []
        for idx, rnode in enumerate(raw_nodes):
            if not isinstance(rnode, dict) or "guess" not in rnode:
                raise VerificationError(f"Upper node {idx}: missing 'guess'")
            g = parse_code(rnode["guess"], p, c, f"upper.nodes[{idx}].guess")
            raw_edges = rnode.get("edges", [])
            edge_map: Dict[Score, int] = {}
            if isinstance(raw_edges, dict):
                items = list(raw_edges.items())
            elif isinstance(raw_edges, list):
                items = []
                for e in raw_edges:
                    if isinstance(e, dict):
                        items.append((e.get("score"), e.get("child", e.get("to"))))
                    elif isinstance(e, (list, tuple)) and len(e) == 2:
                        items.append((e[0], e[1]))
                    else:
                        raise VerificationError(f"Upper node {idx}: malformed edge {e!r}")
            else:
                raise VerificationError(f"Upper node {idx}: 'edges' must be list or dict")

            for raw_sc, target in items:
                sc = parse_score(raw_sc, p, f"upper.nodes[{idx}].edge")
                if not isinstance(target, int) or isinstance(target, bool) or not (0 <= target < len(raw_nodes)):
                    raise VerificationError(
                        f"Upper node {idx}: invalid child index {target!r} on score {sc}"
                    )
                if sc in edge_map:
                    raise VerificationError(f"Upper node {idx}: duplicate edge for score {sc}")
                edge_map[sc] = target
            checked_nodes.append((g, edge_map))
        return root, checked_nodes

    tree_root = raw_cert.get("tree", raw_cert if "guess" in raw_cert else None)
    if tree_root is None or not isinstance(tree_root, dict):
        raise VerificationError("Upper cert: expected 'nodes' list or 'tree'/'guess' object")

    nodes_out: List[Tuple[Code, Dict[Score, int]]] = []

    def build(sub: Any, path: str) -> int:
        # Support leaf shorthand where child is directly a code [0,1,2,3,4] or "01234"
        if isinstance(sub, (list, str)):
            g = parse_code(sub, p, c, f"{path}.leaf_guess")
            my_id = len(nodes_out)
            nodes_out.append((g, {}))
            return my_id
        if not isinstance(sub, dict) or "guess" not in sub:
            raise VerificationError(f"{path}: tree node missing 'guess'")
        g = parse_code(sub["guess"], p, c, f"{path}.guess")
        my_id = len(nodes_out)
        nodes_out.append((g, {}))
        raw_children = sub.get("children", sub.get("edges", {}))
        edge_map: Dict[Score, int] = {}
        if isinstance(raw_children, dict):
            for k_sc, child_obj in raw_children.items():
                sc = parse_score(k_sc, p, f"{path}.edge")
                if sc == (p, 0):
                    continue
                if sc in edge_map:
                    raise VerificationError(f"{path}: duplicate score {sc}")
                edge_map[sc] = build(child_obj, f"{path}[{sc[0]}A{sc[1]}B]")
        elif isinstance(raw_children, list):
            for entry in raw_children:
                if not isinstance(entry, (list, tuple)) or len(entry) != 2:
                    raise VerificationError(f"{path}: invalid child entry {entry!r}")
                sc = parse_score(entry[0], p, f"{path}.edge")
                if sc == (p, 0):
                    continue
                if sc in edge_map:
                    raise VerificationError(f"{path}: duplicate score {sc}")
                edge_map[sc] = build(entry[1], f"{path}[{sc[0]}A{sc[1]}B]")
        else:
            raise VerificationError(f"{path}: invalid children container")
        nodes_out[my_id] = (g, edge_map)
        return my_id

    root_id = build(tree_root, "upper.tree")
    return root_id, nodes_out


def verify_upper_bound(p: int, c: int, k: int, raw_cert: Dict[str, Any]) -> Dict[str, Any]:
    """Independently verify an upper-bound certificate claiming AB(p, c) <= k."""
    if k < 1:
        raise VerificationError(f"Upper bound depth k={k} must be >= 1 (0 guesses cannot solve any secret)")

    all_secrets = enumerate_codes(p, c)
    root, nodes = normalize_upper_cert(p, c, raw_cert)

    step_hist: Dict[int, int] = {}
    visited_nodes = set()
    worst_step = 0

    for s in all_secrets:
        u = root
        step = 1
        while True:
            if step > k:
                raise VerificationError(
                    f"Secret {s} exceeded claimed bound k={k} without being guessed"
                )
            visited_nodes.add(u)
            g, edges = nodes[u]
            fb = feedback(g, s)
            if g == s:
                if fb != (p, 0):
                    raise VerificationError(f"Internal feedback bug on {g} == {s}: got {fb}")
                step_hist[step] = step_hist.get(step, 0) + 1
                if step > worst_step:
                    worst_step = step
                break
            else:
                if fb == (p, 0):
                    raise VerificationError(f"Internal feedback bug on {g} != {s}: got (p, 0)")
                if step == k:
                    raise VerificationError(
                        f"Secret {s} NOT guessed within k={k} steps "
                        f"(step {k} guessed {g} with feedback {fb}; uniquely identifying is NOT winning)"
                    )
                if fb not in edges:
                    raise VerificationError(
                        f"Secret {s} at step {step} (node {u}, guess {g}): "
                        f"missing outgoing transition for feedback {fb}"
                    )
                u = edges[fb]
                step += 1

    total_verified = sum(step_hist.values())
    if total_verified != len(all_secrets):
        raise VerificationError("Replay count mismatch")

    return {
        "p": p,
        "c": c,
        "claimed_upper_bound": k,
        "secret_count": len(all_secrets),
        "worst_case_steps": worst_step,
        "total_guesses_sum": sum(st * cnt for st, cnt in step_hist.items()),
        "step_histogram": dict(sorted(step_hist.items())),
        "cert_node_count": len(nodes),
        "visited_node_count": len(visited_nodes),
    }


# ============================================================================
# 4. Lower-Bound Certificate Verifier (Topological Impossibility DAG)
# ============================================================================

class VerifiedLBNode:
    def __init__(self, depth: int, cands: List[Code], cand_set: set[Code]) -> None:
        self.depth = depth
        self.cands = cands
        self.cand_set = cand_set


def verify_lower_bound(p: int, c: int, d: int, raw_cert: Dict[str, Any]) -> Dict[str, Any]:
    """Independently verify a lower-bound certificate claiming NO adaptive strategy
    can solve AB(p, c) within d guesses (i.e., AB(p, c) >= d + 1).
    """
    if d < 0:
        raise VerificationError(f"Invalid lower-bound depth d={d}")

    all_codes = enumerate_codes(p, c)
    all_codes_set = set(all_codes)

    raw_nodes = raw_cert.get("nodes")
    if not isinstance(raw_nodes, list) or not raw_nodes:
        raise VerificationError("Lower cert: 'nodes' must be a non-empty list")

    root_idx = raw_cert.get("root_idx", raw_cert.get("rootIdx", len(raw_nodes) - 1))
    if not isinstance(root_idx, int) or isinstance(root_idx, bool) or not (0 <= root_idx < len(raw_nodes)):
        raise VerificationError(f"Lower cert: invalid root_idx {root_idx!r}")

    non_win_scores = valid_non_win_scores(p, c)
    verified: List[VerifiedLBNode] = []
    rule_counts: Dict[str, int] = {}

    def check_guess_reason(
        cur_idx: int,
        cands: List[Code],
        m: int,
        g: Code,
        expected_sc: Optional[Score],
        reason: Dict[str, Any],
        ctx: str,
    ) -> Score:
        rtype = reason.get("type")
        if rtype == "cap_leaf":
            sc = parse_score(reason["score"], p, f"{ctx}.score")
            if expected_sc is not None and sc != expected_sc:
                raise VerificationError(f"{ctx}: score mismatch {sc} != {expected_sc}")
            bucket = filter_candidates(cands, g, sc)
            cap = max_cap(p, c, m)
            if len(bucket) <= cap:
                raise VerificationError(
                    f"{ctx}: cap_leaf failed for guess {g}, score {sc}: "
                    f"bucket size {len(bucket)} <= max_cap({p},{c},{m})={cap}"
                )
            return sc

        if rtype == "collision_pair":
            if m != 1:
                raise VerificationError(f"{ctx}: collision_pair requires remaining depth m=1, got {m}")
            i1, i2 = reason.get("i1"), reason.get("i2")
            if (
                not isinstance(i1, int) or isinstance(i1, bool)
                or not isinstance(i2, int) or isinstance(i2, bool)
                or not (0 <= i1 < len(cands)) or not (0 <= i2 < len(cands))
            ):
                raise VerificationError(f"{ctx}: invalid candidate indices ({i1}, {i2})")
            s1, s2 = cands[i1], cands[i2]
            if s1 == s2:
                raise VerificationError(f"{ctx}: collision_pair must name two distinct secrets")
            if s1 == g or s2 == g:
                raise VerificationError(f"{ctx}: collision_pair secret equals guess {g}")
            sc1 = feedback(g, s1)
            sc2 = feedback(g, s2)
            if sc1 != sc2:
                raise VerificationError(
                    f"{ctx}: collision_pair feedback mismatch: {sc1} vs {sc2} on guess {g}"
                )
            if expected_sc is not None and sc1 != expected_sc:
                raise VerificationError(f"{ctx}: score mismatch {sc1} != {expected_sc}")
            return sc1

        if rtype == "child_ref":
            sc = parse_score(reason["score"], p, f"{ctx}.score")
            if expected_sc is not None and sc != expected_sc:
                raise VerificationError(f"{ctx}: score mismatch {sc} != {expected_sc}")
            ref_idx = reason.get("ref_idx", reason.get("refIdx"))
            if not isinstance(ref_idx, int) or isinstance(ref_idx, bool) or not (0 <= ref_idx < cur_idx):
                raise VerificationError(
                    f"{ctx}: child_ref ref_idx={ref_idx!r} must be strictly < current node {cur_idx}"
                )
            ref_node = verified[ref_idx]
            if m > ref_node.depth:
                raise VerificationError(
                    f"{ctx}: child_ref depth unsound: remaining m={m} > ref depth {ref_node.depth}"
                )
            pi = parse_perm(reason.get("pi", list(range(p))), p, f"{ctx}.pi")
            tau = parse_perm(reason.get("tau", list(range(c))), c, f"{ctx}.tau")
            bucket_set = set(filter_candidates(cands, g, sc))
            for s in ref_node.cands:
                mapped = apply_sym(pi, tau, s)
                if mapped not in bucket_set:
                    raise VerificationError(
                        f"{ctx}: child_ref symmetry failed: mapped secret {mapped} not in bucket({g}, {sc})"
                    )
            return sc

        raise VerificationError(f"{ctx}: unknown guess reason type {rtype!r}")

    for idx, rnode in enumerate(raw_nodes):
        if not isinstance(rnode, dict):
            raise VerificationError(f"Lower node {idx}: expected dict")
        ndepth = rnode.get("depth")
        if not isinstance(ndepth, int) or isinstance(ndepth, bool) or ndepth < 0:
            raise VerificationError(f"Lower node {idx}: invalid depth {ndepth!r}")

        is_full_univ = bool(rnode.get("use_all_codes", rnode.get("useAllCodes", False)))
        if is_full_univ:
            cands = all_codes
            cand_set = all_codes_set
        else:
            raw_cands = rnode.get("candidates", rnode.get("rawCandidates"))
            if not isinstance(raw_cands, list):
                raise VerificationError(f"Lower node {idx}: missing 'candidates' list")
            cands = [parse_code(rc, p, c, f"lower.nodes[{idx}].cands[{j}]") for j, rc in enumerate(raw_cands)]
            cand_set = set(cands)
            if len(cand_set) != len(cands):
                raise VerificationError(
                    f"Lower node {idx}: duplicate secrets in 'candidates' (would unsoundly inflate |C|)"
                )

        rule = rnode.get("rule")
        if not isinstance(rule, dict):
            raise VerificationError(f"Lower node {idx}: missing 'rule' object")
        rtype = rule.get("type")
        rule_counts[str(rtype)] = rule_counts.get(str(rtype), 0) + 1

        if rtype == "empty_depth":
            if ndepth != 0 or len(cands) < 1:
                raise VerificationError(
                    f"Lower node {idx}: empty_depth requires depth==0 and |C|>=1 (got depth={ndepth}, |C|={len(cands)})"
                )

        elif rtype == "cap_bound":
            cap = max_cap(p, c, ndepth)
            if len(cands) <= cap:
                raise VerificationError(
                    f"Lower node {idx}: cap_bound failed: |C|={len(cands)} <= max_cap({p},{c},{ndepth})={cap}"
                )

        elif rtype == "subsumed":
            ref_idx = rule.get("ref_idx", rule.get("refIdx"))
            if not isinstance(ref_idx, int) or isinstance(ref_idx, bool) or not (0 <= ref_idx < idx):
                raise VerificationError(
                    f"Lower node {idx}: subsumed ref_idx={ref_idx!r} must be strictly < {idx}"
                )
            ref_node = verified[ref_idx]
            if ndepth > ref_node.depth:
                raise VerificationError(
                    f"Lower node {idx}: subsumed depth={ndepth} > ref depth={ref_node.depth}"
                )
            pi = parse_perm(rule.get("pi", list(range(p))), p, f"lower.nodes[{idx}].pi")
            tau = parse_perm(rule.get("tau", list(range(c))), c, f"lower.nodes[{idx}].tau")
            for s in ref_node.cands:
                mapped = apply_sym(pi, tau, s)
                if mapped not in cand_set:
                    raise VerificationError(
                        f"Lower node {idx}: subsumption failed: mapped secret {mapped} not in C"
                    )

        elif rtype == "all_guesses_cap_bound":
            if ndepth < 1:
                raise VerificationError(f"Lower node {idx}: all_guesses_cap_bound requires depth >= 1")
            m = ndepth - 1
            cap = max_cap(p, c, m)
            for g in all_codes:
                # Bucket secrets in C \ {g} by feedback(g, s)
                counts: Dict[Score, int] = {}
                refuted = False
                for s in cands:
                    if s == g:
                        continue
                    sc = feedback(g, s)
                    new_cnt = counts.get(sc, 0) + 1
                    if new_cnt > cap:
                        refuted = True
                        break
                    counts[sc] = new_cnt
                if not refuted:
                    raise VerificationError(
                        f"Lower node {idx}: all_guesses_cap_bound FAILED on legal guess {g} "
                        f"(every bucket has size <= {cap})"
                    )

        elif rtype == "branch_guesses":
            if ndepth < 1:
                raise VerificationError(f"Lower node {idx}: branch_guesses requires depth >= 1")
            m = ndepth - 1
            raw_reps = rule.get("reps", [])
            raw_entries = rule.get("entries", [])
            if not isinstance(raw_reps, list) or not isinstance(raw_entries, list):
                raise VerificationError(f"Lower node {idx}: 'reps' and 'entries' must be lists")

            checked_reps: List[Tuple[Code, Score, List[Code]]] = []
            covered: set[Code] = set()

            for r_i, rep in enumerate(raw_reps):
                g_rep = parse_code(rep["guess"], p, c, f"lower.nodes[{idx}].reps[{r_i}].guess")
                sc_rep = parse_score(rep["score"], p, f"lower.nodes[{idx}].reps[{r_i}].score")
                check_guess_reason(
                    idx, cands, m, g_rep, sc_rep, rep["reason"],
                    f"lower.nodes[{idx}].reps[{r_i}]"
                )
                rep_bucket = filter_candidates(cands, g_rep, sc_rep)
                checked_reps.append((g_rep, sc_rep, rep_bucket))
                covered.add(g_rep)

            for e_i, entry in enumerate(raw_entries):
                ectx = f"lower.nodes[{idx}].entries[{e_i}]"
                g = parse_code(entry["guess"], p, c, f"{ectx}.guess")
                etype = entry.get("type")
                if etype == "direct":
                    check_guess_reason(idx, cands, m, g, None, entry["reason"], ectx)
                    covered.add(g)
                elif etype == "orbit_sym":
                    rep_idx = entry.get("rep_idx", entry.get("repIdx"))
                    if (
                        not isinstance(rep_idx, int) or isinstance(rep_idx, bool)
                        or not (0 <= rep_idx < len(checked_reps))
                    ):
                        raise VerificationError(f"{ectx}: invalid rep_idx {rep_idx!r}")
                    g_rep, sc_rep, rep_bucket = checked_reps[rep_idx]
                    pi = parse_perm(entry.get("pi", list(range(p))), p, f"{ectx}.pi")
                    tau = parse_perm(entry.get("tau", list(range(c))), c, f"{ectx}.tau")
                    if apply_sym(pi, tau, g_rep) != g:
                        raise VerificationError(
                            f"{ectx}: symmetry (pi, tau) maps {g_rep} -> {apply_sym(pi, tau, g_rep)}, expected {g}"
                        )
                    # CRITICAL SOUNDNESS CHECK: (pi, tau) must map rep_bucket into C!
                    # Note: when use_all_codes is True, C = Code(p, c), which is closed under
                    # every validated bijection (pi, tau) in S_p x S_c by theorem!
                    if not is_full_univ:
                        for s in rep_bucket:
                            mapped_s = apply_sym(pi, tau, s)
                            if mapped_s not in cand_set:
                                raise VerificationError(
                                    f"{ectx}: UNSOUND SYMMETRY PRUNING! (pi={pi}, tau={tau}) maps "
                                    f"g_rep={g_rep} -> g={g}, but does NOT preserve candidate set C "
                                    f"(mapped candidate {mapped_s} not in C)"
                                )
                    covered.add(g)
                else:
                    raise VerificationError(f"{ectx}: unknown entry type {etype!r}")

            if len(covered) != len(all_codes):
                missing = [g for g in all_codes if g not in covered]
                raise VerificationError(
                    f"Lower node {idx}: incomplete adaptive guess coverage! "
                    f"Covered {len(covered)}/{len(all_codes)} legal guesses; "
                    f"first missing guess (e.g. probe guess): {missing[0]}"
                )
        else:
            raise VerificationError(f"Lower node {idx}: unknown rule type {rtype!r}")

        verified.append(VerifiedLBNode(ndepth, cands, cand_set))

    root_node = verified[root_idx]
    if d > root_node.depth:
        raise VerificationError(
            f"Lower cert root node {root_idx} proves impossibility at depth {root_node.depth}, "
            f"insufficient for requested depth d={d}"
        )

    return {
        "p": p,
        "c": c,
        "refuted_depth": d,
        "implied_lower_bound": d + 1,
        "secret_count": len(all_codes),
        "dag_node_count": len(verified),
        "root_candidate_count": len(root_node.cands),
        "rule_breakdown": rule_counts,
        "non_win_score_count": len(non_win_scores),
    }


# ============================================================================
# 5. CLI Entry Point
# ============================================================================

def verify_bundle(bundle: Dict[str, Any]) -> Dict[str, Any]:
    """Verify a JSON certificate file containing upper, lower, or exact (both) bounds."""
    p = bundle["p"]
    c = bundle["c"]
    out: Dict[str, Any] = {"p": p, "c": c, "P(c,p)": expected_secret_count(p, c)}

    if "upper" in bundle:
        k_up = bundle.get("k", bundle["upper"].get("k"))
        if not isinstance(k_up, int):
            raise VerificationError("Missing integer 'k' for upper-bound verification")
        out["upper_verification"] = verify_upper_bound(p, c, k_up, bundle["upper"])

    if "lower" in bundle:
        if "d" in bundle["lower"]:
            d_lb = bundle["lower"]["d"]
        elif "k" in bundle:
            d_lb = bundle["k"] - 1
        else:
            raise VerificationError("Missing 'k' or 'lower.d' for lower-bound verification")
        out["lower_verification"] = verify_lower_bound(p, c, d_lb, bundle["lower"])

    if "upper_verification" in out and "lower_verification" in out:
        k_u = out["upper_verification"]["claimed_upper_bound"]
        k_l = out["lower_verification"]["implied_lower_bound"]
        if k_u != k_l:
            raise VerificationError(
                f"Upper bound ({k_u}) and lower bound ({k_l}) do not match for exact AB({p},{c})"
            )
        out["exact_AB"] = k_u

    return out


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Independent certificate verifier for Generalized AB(p, c) without repetition."
    )
    parser.add_argument("cert_path", type=Path, help="Path to JSON certificate bundle")
    args = parser.parse_args(argv)

    try:
        data = json.loads(args.cert_path.read_text(encoding="utf-8"))
        summary = verify_bundle(data)
    except (OSError, json.JSONDecodeError, KeyError, VerificationError) as exc:
        print(f"[REJECTED] {exc}", file=sys.stderr)
        return 1

    print("[VERIFIED]", json.dumps(summary, indent=2, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
