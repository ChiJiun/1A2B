#!/usr/bin/env python3
"""
Clean-room verifier for ab-proof certificates, implemented strictly from
ab-proof/SPEC.md (AB_STRATEGY_CERT v1 and AB_REFUTE_CERT v1) using only the
Python 3 standard library on a single CPU thread.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import math
import re
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

FEEDBACK_RE = re.compile(r"^(0|[1-9][0-9]*)A(0|[1-9][0-9]*)B$")


class SpecError(Exception):
    """Raised when a certificate violates SPEC.md syntax or semantics."""


def parse_strict_uint(tok: str, label: str) -> int:
    if not tok or not tok.isascii() or not tok.isdigit():
        raise SpecError(f"Invalid unsigned integer for {label}: {tok!r}")
    if len(tok) > 1 and tok[0] == "0":
        raise SpecError(f"Leading zero not allowed for {label}: {tok!r}")
    return int(tok)


def parse_code(tok: str, p: int, c: int, label: str) -> Tuple[int, ...]:
    parts = tok.split(",")
    if len(parts) != p:
        raise SpecError(f"Invalid code length for {label} (expected {p}): {tok!r}")
    vals = tuple(parse_strict_uint(x, f"{label} symbol") for x in parts)
    seen = 0
    for v in vals:
        if v >= c:
            raise SpecError(f"Symbol {v} out of range 0..{c - 1} in {label}: {tok!r}")
        bit = 1 << v
        if seen & bit:
            raise SpecError(f"Duplicate symbol {v} in {label}: {tok!r}")
        seen |= bit
    return vals


def parse_perm(tok: str, n: int, label: str) -> Tuple[int, ...]:
    parts = tok.split(",")
    if len(parts) != n:
        raise SpecError(f"Invalid permutation length for {label} (expected {n}): {tok!r}")
    vals = tuple(parse_strict_uint(x, f"{label} entry") for x in parts)
    if len(set(vals)) != n or any(v >= n for v in vals):
        raise SpecError(f"Not a bijection on 0..{n - 1} for {label}: {tok!r}")
    return vals


def reachable_feedbacks(p: int, c: int) -> Tuple[Set[Tuple[int, int]], Set[Tuple[int, int]]]:
    min_sum = max(0, 2 * p - c)
    all_r: Set[Tuple[int, int]] = set()
    for a in range(p + 1):
        for b in range(p - a + 1):
            if a + b < min_sum:
                continue
            if a == p - 1 and b == 1:
                continue
            all_r.add((a, b))
    r_nt = set(all_r)
    r_nt.remove((p, 0))
    return all_r, r_nt


def parse_feedback(tok: str, r_nt: Set[Tuple[int, int]], label: str) -> Tuple[int, int]:
    m = FEEDBACK_RE.match(tok)
    if not m:
        raise SpecError(f"Invalid feedback syntax for {label}: {tok!r}")
    r = (int(m.group(1)), int(m.group(2)))
    if r not in r_nt:
        raise SpecError(f"Feedback {tok!r} is not in R_nt(p, c) for {label}")
    return r


def code_mask(code: Tuple[int, ...]) -> int:
    m = 0
    for x in code:
        m |= 1 << x
    return m


def feedback_pair(g: Tuple[int, ...], gm: int, s: Tuple[int, ...], sm: int) -> Tuple[int, int]:
    a = 0
    for gx, sx in zip(g, s):
        if gx == sx:
            a += 1
    b = (gm & sm).bit_count() - a
    return (a, b)


def apply_tau(x: Tuple[int, ...], sigma: Tuple[int, ...], rho: Tuple[int, ...]) -> Tuple[int, ...]:
    # SPEC §1: (tau(x))_{rho(j)} = sigma(x_j) for all j in 0..p-1
    out = [0] * len(x)
    for j, v in enumerate(x):
        out[rho[j]] = sigma[v]
    return tuple(out)


def read_cert_lines(path: Path) -> Tuple[List[str], str]:
    raw = path.read_bytes()
    sha256 = hashlib.sha256(raw).hexdigest()
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as e:
        raise SpecError(f"File is not valid UTF-8: {e}") from e
    text = text.replace("\r\n", "\n")
    if "\r" in text:
        raise SpecError("Bare CR line ending not allowed (use LF or CRLF)")
    if text.endswith("\n"):
        text = text[:-1]
    if not text:
        raise SpecError("Empty certificate file")
    lines = text.split("\n")
    for idx, line in enumerate(lines, start=1):
        if line == "":
            raise SpecError(f"Blank line not allowed at line {idx}")
    return lines, sha256


# =============================================================================
# Upper-Bound Verifier (SPEC §2: AB_STRATEGY_CERT v1)
# =============================================================================


@dataclass(frozen=True)
class StrategyNode:
    guess: Tuple[int, ...]
    guess_mask: int
    edges: Dict[Tuple[int, int], int]


def verify_upper(path: Path) -> Dict[str, object]:
    t0 = time.perf_counter()
    lines, sha256 = read_cert_lines(path)

    if len(lines) < 7:
        raise SpecError(f"Too few lines for AB_STRATEGY_CERT v1: {len(lines)}")
    if lines[0] != "AB_STRATEGY_CERT v1":
        raise SpecError(f"Invalid header line 1: {lines[0]!r}")

    def parse_kv(line_idx: int, key: str) -> int:
        toks = lines[line_idx].split(" ")
        if len(toks) != 2 or toks[0] != key:
            raise SpecError(f"Expected '{key} <int>' at line {line_idx + 1}, got {lines[line_idx]!r}")
        return parse_strict_uint(toks[1], key)

    p = parse_kv(1, "P")
    c = parse_kv(2, "C")
    depth = parse_kv(3, "DEPTH")
    m_nodes = parse_kv(4, "NODES")

    if p < 1 or c < p:
        raise SpecError(f"Invalid parameters P={p}, C={c} (require 1 <= P <= C)")
    if depth < 1:
        raise SpecError(f"Invalid DEPTH={depth} (require DEPTH >= 1)")
    if m_nodes < 1:
        raise SpecError(f"Invalid NODES={m_nodes} (require NODES >= 1)")
    if len(lines) != m_nodes + 6:
        raise SpecError(f"Line count mismatch: expected {m_nodes + 6}, got {len(lines)}")
    if lines[-1] != "END":
        raise SpecError(f"Expected 'END' on final line, got {lines[-1]!r}")

    _, r_nt = reachable_feedbacks(p, c)

    nodes: List[StrategyNode] = []
    for nid in range(m_nodes):
        line = lines[5 + nid]
        toks = line.split(" ")
        if len(toks) < 3:
            raise SpecError(f"Too few tokens at node line {nid}: {line!r}")
        parsed_id = parse_strict_uint(toks[0], f"node id at line {5 + nid + 1}")
        if parsed_id != nid:
            raise SpecError(f"Non-consecutive node id: expected {nid}, got {parsed_id}")
        guess = parse_code(toks[1], p, c, f"node {nid} guess")
        nchild = parse_strict_uint(toks[2], f"node {nid} nchild")
        if len(toks) != 3 + nchild:
            raise SpecError(
                f"Node {nid} declares nchild={nchild} but has {len(toks) - 3} edge tokens"
            )
        edges: Dict[Tuple[int, int], int] = {}
        for e_idx in range(nchild):
            etok = toks[3 + e_idx]
            eparts = etok.split(":")
            if len(eparts) != 2:
                raise SpecError(f"Invalid edge syntax in node {nid}: {etok!r}")
            r = parse_feedback(eparts[0], r_nt, f"node {nid} edge {e_idx}")
            if r in edges:
                raise SpecError(f"Duplicate feedback {eparts[0]!r} in node {nid}")
            child = parse_strict_uint(eparts[1], f"node {nid} edge {e_idx} target")
            if child >= m_nodes:
                raise SpecError(f"Child id {child} out of range 0..{m_nodes - 1} in node {nid}")
            edges[r] = child
        nodes.append(StrategyNode(guess=guess, guess_mask=code_mask(guess), edges=edges))

    # Exhaustive replay over all P(c, p) legal secrets
    win = (p, 0)
    expected_n = math.perm(c, p)
    visited_nodes: Set[int] = set()
    max_steps = 0
    total_steps = 0
    secrets_checked = 0

    if p == 5:
        for s in itertools.permutations(range(c), 5):
            s0, s1, s2, s3, s4 = s
            sm = (1 << s0) | (1 << s1) | (1 << s2) | (1 << s3) | (1 << s4)
            cur = 0
            steps = 0
            while True:
                visited_nodes.add(cur)
                steps += 1
                if steps > depth:
                    raise SpecError(f"Secret {s} exceeded DEPTH={depth}")
                nd = nodes[cur]
                g0, g1, g2, g3, g4 = nd.guess
                a = (g0 == s0) + (g1 == s1) + (g2 == s2) + (g3 == s3) + (g4 == s4)
                b = (nd.guess_mask & sm).bit_count() - a
                if a == 5 and b == 0:
                    if nd.guess != s:
                        raise SpecError(f"Internal mismatch: 5A0B but {nd.guess} != {s}")
                    break
                nxt = nd.edges.get((a, b))
                if nxt is None:
                    raise SpecError(
                        f"Missing edge {a}A{b}B at node {cur} (guess={nd.guess}) for secret {s}"
                    )
                cur = nxt
            secrets_checked += 1
            if steps > max_steps:
                max_steps = steps
            total_steps += steps
    else:
        for s in itertools.permutations(range(c), p):
            sm = code_mask(s)
            cur = 0
            steps = 0
            while True:
                visited_nodes.add(cur)
                steps += 1
                if steps > depth:
                    raise SpecError(f"Secret {s} exceeded DEPTH={depth}")
                nd = nodes[cur]
                r = feedback_pair(nd.guess, nd.guess_mask, s, sm)
                if r == win:
                    if nd.guess != s:
                        raise SpecError(f"Internal mismatch: win but {nd.guess} != {s}")
                    break
                nxt = nd.edges.get(r)
                if nxt is None:
                    raise SpecError(
                        f"Missing edge {r[0]}A{r[1]}B at node {cur} (guess={nd.guess}) for secret {s}"
                    )
                cur = nxt
            secrets_checked += 1
            if steps > max_steps:
                max_steps = steps
            total_steps += steps

    if secrets_checked != expected_n:
        raise SpecError(f"Expected {expected_n} secrets, checked {secrets_checked}")

    elapsed = time.perf_counter() - t0
    return {
        "mode": "verify-upper",
        "status": "VERIFIED",
        "file": str(path),
        "sha256": sha256,
        "p": p,
        "c": c,
        "depth": depth,
        "nodes": m_nodes,
        "secrets_checked": secrets_checked,
        "max_steps": max_steps,
        "avg_steps": total_steps / secrets_checked,
        "unreachable_nodes": m_nodes - len(visited_nodes),
        "elapsed_s": elapsed,
    }


# =============================================================================
# Stabilizer & Exact Orbit Machinery (SPEC §3.2)
# =============================================================================


class HistoryStabilizer:
    """
    Exact representation of Stab(H) = {(sigma, rho) in S_c x S_p : tau(g_i) = g_i for all i}.
    Let U be the symbols appearing in H and F = Sigma_c \\ U be unused symbols.
    Each valid rho in S_p uniquely determines sigma|_U : U -> U, while sigma|_F is
    an arbitrary bijection on F.
    """

    def __init__(self, p: int, c: int, guesses: Sequence[Tuple[int, ...]]):
        self.p = p
        self.c = c
        self.guesses = tuple(guesses)
        if not guesses:
            self.empty = True
            self.used: Tuple[int, ...] = ()
            self.free: Tuple[int, ...] = tuple(range(c))
            self.p_group: List[Tuple[Tuple[int, ...], Dict[int, int]]] = []
            return

        self.empty = False
        used_set: Set[int] = set()
        for g in guesses:
            used_set.update(g)
        self.used = tuple(sorted(used_set))
        self.used_set = frozenset(used_set)
        self.free = tuple(s for s in range(c) if s not in used_set)
        self.n_free = len(self.free)

        # Find all rho in S_p that extend to a valid bijection sigma_U: U -> U
        # satisfying sigma_U(g_i[j]) = g_i[rho[j]] for all i, j.
        p_group: List[Tuple[Tuple[int, ...], Dict[int, int]]] = []
        for rho in itertools.permutations(range(p)):
            sigma_u: Dict[int, int] = {}
            inv_seen: Set[int] = set()
            ok = True
            for g in guesses:
                for j in range(p):
                    src = g[j]
                    dst = g[rho[j]]
                    prev = sigma_u.get(src)
                    if prev is None:
                        if dst in inv_seen:
                            ok = False
                            break
                        sigma_u[src] = dst
                        inv_seen.add(dst)
                    elif prev != dst:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                p_group.append((rho, sigma_u))
        self.p_group = p_group
        self._orbit_reps_cache: Optional[List[Tuple[int, ...]]] = None

    def _masked_orbit(self, g: Tuple[int, ...]) -> Tuple[Tuple[int, ...], int, int]:
        """
        Returns (canonical_masked_tuple, num_distinct_masked_images, num_free_slots).
        Uses -1 as the FREE placeholder.
        """
        p = self.p
        used_set = self.used_set
        n_free_slots = 0
        for v in g:
            if v not in used_set:
                n_free_slots += 1
        imgs: Set[Tuple[int, ...]] = set()
        for rho, sigma_u in self.p_group:
            img = [-1] * p
            for j in range(p):
                v = g[j]
                if v in used_set:
                    img[rho[j]] = sigma_u[v]
            imgs.add(tuple(img))
        return min(imgs), len(imgs), n_free_slots

    def verify_orbit_coverage(self, reps: Sequence[Tuple[int, ...]]) -> Tuple[bool, int, int]:
        """
        Verifies union_{g in reps} Stab(H).g == X.
        Returns (covered_all, total_covered_codes, num_distinct_orbits).
        """
        total_n = math.perm(self.c, self.p)
        if self.empty:
            # G = S_c x S_p acts transitively on X; any >=1 valid guess covers all of X.
            return (len(reps) >= 1), (total_n if reps else 0), (1 if reps else 0)

        # Optimization when |P_H| == 1 (trivial position stabilizer):
        # each masked image is just mask(g) itself.
        seen_orbits: Dict[Tuple[int, ...], int] = {}
        n_free = self.n_free
        perm_free = [math.perm(n_free, m) if m <= n_free else 0 for m in range(self.p + 1)]

        if len(self.p_group) == 1:
            used_set = self.used_set
            for g in reps:
                m_cnt = 0
                masked = tuple(v if v in used_set else -1 for v in g)
                if masked not in seen_orbits:
                    for v in masked:
                        if v == -1:
                            m_cnt += 1
                    seen_orbits[masked] = perm_free[m_cnt]
        else:
            for g in reps:
                canon, n_imgs, m_cnt = self._masked_orbit(g)
                if canon not in seen_orbits:
                    seen_orbits[canon] = n_imgs * perm_free[m_cnt]

        covered = sum(seen_orbits.values())
        return (covered == total_n), covered, len(seen_orbits)

    def orbit_representatives(self) -> List[Tuple[int, ...]]:
        """Enumerate one exact code representative per Stab(H)-orbit on X."""
        if self._orbit_reps_cache is not None:
            return self._orbit_reps_cache
        if self.empty:
            self._orbit_reps_cache = [tuple(range(self.p))]
            return self._orbit_reps_cache

        p = self.p
        used = self.used
        free = self.free
        n_free = self.n_free
        p_group = self.p_group

        # Generate all valid masked tuples: k distinct elements from U, p-k FREE (-1), with p-k <= n_free
        canon_masks: Set[Tuple[int, ...]] = set()
        max_free = min(p, n_free)
        min_used = p - max_free

        if len(p_group) == 1:
            for k in range(min_used, min(p, len(used)) + 1):
                for pos_comb in itertools.combinations(range(p), k):
                    for sym_perm in itertools.permutations(used, k):
                        m = [-1] * p
                        for pos, sym in zip(pos_comb, sym_perm):
                            m[pos] = sym
                        canon_masks.add(tuple(m))
        else:
            for k in range(min_used, min(p, len(used)) + 1):
                for pos_comb in itertools.combinations(range(p), k):
                    for sym_perm in itertools.permutations(used, k):
                        m = [-1] * p
                        for pos, sym in zip(pos_comb, sym_perm):
                            m[pos] = sym
                        # Canonicalize under P_H
                        best: Optional[Tuple[int, ...]] = None
                        for rho, sigma_u in p_group:
                            img = [-1] * p
                            for j in range(p):
                                v = m[j]
                                if v != -1:
                                    img[rho[j]] = sigma_u[v]
                            t_img = tuple(img)
                            if best is None or t_img < best:
                                best = t_img
                        assert best is not None
                        canon_masks.add(best)

        reps: List[Tuple[int, ...]] = []
        for cm in sorted(canon_masks):
            code = list(cm)
            fi = 0
            for j in range(p):
                if code[j] == -1:
                    code[j] = free[fi]
                    fi += 1
            reps.append(tuple(code))
        self._orbit_reps_cache = reps
        return reps


# =============================================================================
# Bit-Sliced Candidate Set Filter (exact, O(p) bitwise ops per guess)
# =============================================================================


class BitSlicedCandidates:
    """
    Exact bit-sliced representation of a candidate subset S of X.
    Allows computing the exact bitmask of {s in S : f(g, s) == (A, B)}
    using O(p * (A + B + 1)) C-speed bitwise operations on Python ints.
    """

    def __init__(self, p: int, c: int, codes: Sequence[Tuple[int, ...]]):
        self.p = p
        self.c = c
        self.codes = codes
        self.m = len(codes)
        self.all_ones = (1 << self.m) - 1

        pos_bits = [[0] * c for _ in range(p)]
        has_bits = [0] * c
        for idx, code in enumerate(codes):
            bit = 1 << idx
            for j, sym in enumerate(code):
                pos_bits[j][sym] |= bit
                has_bits[sym] |= bit
        self.pos_bits = pos_bits
        self.has_bits = has_bits

    @staticmethod
    def _exact_count_mask(universe: int, vecs: Sequence[int], target: int) -> int:
        if universe == 0:
            return 0
        if target == 0:
            union = 0
            for v in vecs:
                union |= v
            return universe & ~union
        dp = [0] * (target + 1)
        dp[0] = universe
        for v in vecs:
            for t in range(target, 0, -1):
                dp[t] = (dp[t] & ~v) | (dp[t - 1] & v)
            dp[0] &= ~v
        return dp[target]

    def cell_mask(self, g: Tuple[int, ...], r: Tuple[int, int]) -> int:
        a, b = r
        pos_bits = self.pos_bits
        has_bits = self.has_bits
        e_vecs = [pos_bits[j][g[j]] for j in range(self.p)]
        mask_a = self._exact_count_mask(self.all_ones, e_vecs, a)
        if mask_a == 0:
            return 0
        b_vecs = [has_bits[g[j]] ^ e_vecs[j] for j in range(self.p)]
        return self._exact_count_mask(mask_a, b_vecs, b)

    def extract_codes(self, mask: int) -> List[Tuple[int, ...]]:
        codes = self.codes
        out: List[Tuple[int, ...]] = []
        m = mask
        while m:
            lsb = m & -m
            out.append(codes[lsb.bit_length() - 1])
            m ^= lsb
        return out


# =============================================================================
# Capacity Upper Bounds (SPEC §3.3)
# =============================================================================


class CapacityOracle:
    """
    Independently recomputes all capacity tables from SPEC.md §3.3:
      - I_d
      - cap2(X), cap2(r)
      - cap3(X), cap3(r)  (exact!)
      - cap4(X)
      - cap4_ub(r)
      - cap5_ub(X)
      - UB_cap(d, H)
    """

    def __init__(self, p: int, c: int):
        self.p = p
        self.c = c
        self.n = math.perm(c, p)
        self.all_r, self.r_nt = reachable_feedbacks(p, c)
        self.r_nt_list = sorted(self.r_nt)
        self.r_count_all = len(self.all_r)
        self.r_count_nt = len(self.r_nt)
        self.g0 = tuple(range(p))
        self.g0_mask = code_mask(self.g0)
        self.stride = p + 1

        self.codes: List[Tuple[int, ...]] = list(itertools.permutations(range(c), p))
        self.masks: List[int] = [code_mask(x) for x in self.codes]

        # Precompute feedback of every s in X against g0
        self.fb0_of: List[Tuple[int, int]] = [
            feedback_pair(self.g0, self.g0_mask, s, sm)
            for s, sm in zip(self.codes, self.masks)
        ]
        self.class_g0: Dict[Tuple[int, int], List[int]] = {r: [] for r in self.r_nt_list}
        for idx, r in enumerate(self.fb0_of):
            if r in self.class_g0:
                self.class_g0[r].append(idx)

        # Stab([g0]) orbit reps on X
        self.stab_g0 = HistoryStabilizer(p, c, [self.g0])
        self.reps_g0 = self.stab_g0.orbit_representatives()

        # Lazy caches
        self._computed = False
        self.cap2_x: int = 0
        self.cap2_r: Dict[Tuple[int, int], int] = {}
        self.cap3_x: int = 0
        self.cap3_r: Dict[Tuple[int, int], int] = {}
        self.cap4_x: int = 0
        self.cap4_ub_r: Dict[Tuple[int, int], int] = {}
        self.cap5_ub_x: int = 0

    def info_bound(self, d: int) -> int:
        if d <= 0:
            return 0
        val = 1
        k_nt = self.r_count_nt
        for _ in range(1, d):
            val = min(1 + k_nt * val, self.n)
        return val

    def _distinct_fb_count_fast(
        self, g: Tuple[int, ...], gm: int, idxs: Sequence[int], stop_at: int
    ) -> int:
        codes = self.codes
        masks = self.masks
        seen = 0
        cnt = 0
        stride = self.stride
        if self.p == 5:
            g0, g1, g2, g3, g4 = g
            for idx in idxs:
                s0, s1, s2, s3, s4 = codes[idx]
                a = (g0 == s0) + (g1 == s1) + (g2 == s2) + (g3 == s3) + (g4 == s4)
                b = (gm & masks[idx]).bit_count() - a
                bit = 1 << (a * 6 + b)
                if not (seen & bit):
                    seen |= bit
                    cnt += 1
                    if cnt >= stop_at:
                        return cnt
        else:
            for idx in idxs:
                a, b = feedback_pair(g, gm, codes[idx], masks[idx])
                bit = 1 << (a * stride + b)
                if not (seen & bit):
                    seen |= bit
                    cnt += 1
                    if cnt >= stop_at:
                        return cnt
        return cnt

    def _exact_cap2_subset(
        self,
        idxs: Sequence[int],
        ub: int,
        g2: Tuple[int, ...],
        stab_reps_cache: Dict[Tuple[int, ...], List[Tuple[Tuple[int, ...], int]]],
    ) -> int:
        m = len(idxs)
        if m <= 2:
            return m
        if ub <= 2:
            return ub

        # Fast probe with elements inside idxs first (often hits ub immediately)
        best = 2
        codes = self.codes
        masks = self.masks
        for idx in idxs[:8]:
            v = self._distinct_fb_count_fast(codes[idx], masks[idx], idxs, ub)
            if v > best:
                best = v
                if best >= ub:
                    return ub

        # Exhaustive scan over Stab([g0, g2]) orbit representatives
        reps_with_masks = stab_reps_cache.get(g2)
        if reps_with_masks is None:
            stab = HistoryStabilizer(self.p, self.c, [self.g0, g2])
            reps = stab.orbit_representatives()
            reps_with_masks = [(r, code_mask(r)) for r in reps]
            stab_reps_cache[g2] = reps_with_masks

        for g3, g3m in reps_with_masks:
            v = self._distinct_fb_count_fast(g3, g3m, idxs, ub)
            if v > best:
                best = v
                if best >= ub:
                    return ub
        return best

    def ensure_computed(self) -> None:
        if self._computed:
            return

        # 1. Exact cap2(X) and cap2(r)
        self.cap2_x = min(self.r_count_nt + 1, self.n)
        reps_g0_masks = [(g2, code_mask(g2)) for g2 in self.reps_g0]
        for r in self.r_nt_list:
            idxs = self.class_g0[r]
            ub = min(len(idxs), self.cap2_x)
            best = 0
            for g2, g2m in reps_g0_masks:
                v = self._distinct_fb_count_fast(g2, g2m, idxs, ub)
                if v > best:
                    best = v
                    if best >= ub:
                        break
            self.cap2_r[r] = best

        # 2. Exact cap3(X)
        self.cap3_x = min(1 + sum(self.cap2_r[r] for r in self.r_nt_list), self.n)

        # 3. Partition X by (f(g0, s), f(g2, s)) for each orbit rep g2 of Stab([g0])
        #    Used for both exact cap3(r) and cap4_ub(r)!
        partitions: List[Tuple[Tuple[int, ...], Tuple[int, int], Dict[Tuple[int, int], Dict[Tuple[int, int], List[int]]]]] = []
        win = (self.p, 0)
        codes = self.codes
        masks = self.masks
        fb0_of = self.fb0_of

        for g2, g2m in reps_g0_masks:
            r_of_g2 = feedback_pair(self.g0, self.g0_mask, g2, g2m)
            by_r1: Dict[Tuple[int, int], Dict[Tuple[int, int], List[int]]] = {
                r: {} for r in self.r_nt_list
            }
            if self.p == 5:
                g0_0, g0_1, g0_2, g0_3, g0_4 = g2
                for idx in range(self.n):
                    r1 = fb0_of[idx]
                    if r1 == win:
                        continue
                    s0, s1, s2, s3, s4 = codes[idx]
                    a = (g0_0 == s0) + (g0_1 == s1) + (g0_2 == s2) + (g0_3 == s3) + (g0_4 == s4)
                    b = (g2m & masks[idx]).bit_count() - a
                    if a == 5 and b == 0:
                        continue
                    r2 = (a, b)
                    bucket = by_r1[r1]
                    lst = bucket.get(r2)
                    if lst is None:
                        bucket[r2] = [idx]
                    else:
                        lst.append(idx)
            else:
                for idx in range(self.n):
                    r1 = fb0_of[idx]
                    if r1 == win:
                        continue
                    r2 = feedback_pair(g2, g2m, codes[idx], masks[idx])
                    if r2 == win:
                        continue
                    bucket = by_r1[r1]
                    lst = bucket.get(r2)
                    if lst is None:
                        bucket[r2] = [idx]
                    else:
                        lst.append(idx)
            partitions.append((g2, r_of_g2, by_r1))

        # Exact cap3(r) with exact branch-and-bound over g2
        stab_reps_cache: Dict[Tuple[int, ...], List[Tuple[Tuple[int, ...], int]]] = {}
        for r1 in self.r_nt_list:
            class_size = len(self.class_g0[r1])
            cap2_r1 = self.cap2_r[r1]
            # Sort g2 candidates by upper bound descending so high best is found early
            scored = []
            for g2, r_of_g2, by_r1 in partitions:
                ind = 1 if r_of_g2 == r1 else 0
                bucket = by_r1[r1]
                ub_g2 = ind + sum(
                    min(len(cell), cap2_r1, self.cap2_r[r2])
                    for r2, cell in bucket.items()
                )
                scored.append((ub_g2, ind, g2, bucket))
            scored.sort(key=lambda x: x[0], reverse=True)

            best_r1 = 0
            for ub_g2, ind, g2, bucket in scored:
                if ub_g2 <= best_r1:
                    break
                running_ub = ub_g2
                total = ind
                aborted = False
                # Evaluate larger cells first (they hit their ub fastest)
                for r2, cell in sorted(bucket.items(), key=lambda kv: len(kv[1]), reverse=True):
                    cell_ub = min(len(cell), cap2_r1, self.cap2_r[r2])
                    exact = self._exact_cap2_subset(cell, cell_ub, g2, stab_reps_cache)
                    total += exact
                    running_ub -= (cell_ub - exact)
                    if running_ub <= best_r1:
                        aborted = True
                        break
                if not aborted and total > best_r1:
                    best_r1 = total
                    if best_r1 >= class_size:
                        best_r1 = class_size
                        break
            self.cap3_r[r1] = min(class_size, best_r1)

        # 4. Exact cap4(X)
        self.cap4_x = min(1 + sum(self.cap3_r[r] for r in self.r_nt_list), self.n)

        # 5. Strict cap4_ub(r)
        for r1 in self.r_nt_list:
            class_size = len(self.class_g0[r1])
            cap3_r1 = self.cap3_r[r1]
            best_ub4 = 0
            for _g2, r_of_g2, by_r1 in partitions:
                ind = 1 if r_of_g2 == r1 else 0
                val = ind + sum(
                    min(len(cell), cap3_r1, self.cap3_r[r2])
                    for r2, cell in by_r1[r1].items()
                )
                if val > best_ub4:
                    best_ub4 = val
            self.cap4_ub_r[r1] = min(class_size, self.cap4_x, best_ub4)

        # 6. Strict cap5_ub(X)
        self.cap5_ub_x = min(1 + sum(self.cap4_ub_r[r] for r in self.r_nt_list), self.n)
        self._computed = True

    def ub_cap(self, d: int, history: Sequence[Tuple[Tuple[int, ...], Tuple[int, int]]]) -> int:
        if d <= 0:
            return 0
        if d == 1:
            return 1
        self.ensure_computed()
        if d == 2:
            ans = self.cap2_x
            for _, r in history:
                v = self.cap2_r[r]
                if v < ans:
                    ans = v
            return ans
        if d == 3:
            ans = self.cap3_x
            for _, r in history:
                v = self.cap3_r[r]
                if v < ans:
                    ans = v
            return ans
        if d == 4:
            ans = self.cap4_x
            for _, r in history:
                v = self.cap4_ub_r[r]
                if v < ans:
                    ans = v
            return ans
        if d == 5:
            return self.cap5_ub_x
        return self.info_bound(d)


# =============================================================================
# Lower-Bound Verifier (SPEC §3: AB_REFUTE_CERT v1)
# =============================================================================


@dataclass(frozen=True)
class RefuteNode:
    nid: int
    rem_depth: int
    rule: str
    branches: Tuple[Tuple[Tuple[int, ...], Tuple[int, int], int], ...] = ()
    iso_target: int = -1
    iso_sigma: Tuple[int, ...] = ()
    iso_rho: Tuple[int, ...] = ()


def parse_refute_cert(path: Path) -> Tuple[int, int, int, int, List[RefuteNode], str]:
    lines, sha256 = read_cert_lines(path)
    if len(lines) < 8:
        raise SpecError(f"Too few lines for AB_REFUTE_CERT v1: {len(lines)}")
    if lines[0] != "AB_REFUTE_CERT v1":
        raise SpecError(f"Invalid header line 1: {lines[0]!r}")

    def parse_kv(line_idx: int, key: str) -> int:
        toks = lines[line_idx].split(" ")
        if len(toks) != 2 or toks[0] != key:
            raise SpecError(f"Expected '{key} <int>' at line {line_idx + 1}, got {lines[line_idx]!r}")
        return parse_strict_uint(toks[1], key)

    p = parse_kv(1, "P")
    c = parse_kv(2, "C")
    depth = parse_kv(3, "DEPTH")
    root_id = parse_kv(4, "ROOT")
    m_nodes = parse_kv(5, "NODES")

    if p < 1 or c < p:
        raise SpecError(f"Invalid parameters P={p}, C={c} (require 1 <= P <= C)")
    if m_nodes < 1:
        raise SpecError(f"Invalid NODES={m_nodes} (require NODES >= 1)")
    if root_id >= m_nodes:
        raise SpecError(f"ROOT={root_id} out of range 0..{m_nodes - 1}")
    if len(lines) != m_nodes + 7:
        raise SpecError(f"Line count mismatch: expected {m_nodes + 7}, got {len(lines)}")
    if lines[-1] != "END":
        raise SpecError(f"Expected 'END' on final line, got {lines[-1]!r}")

    _, r_nt = reachable_feedbacks(p, c)
    nodes: List[RefuteNode] = []

    for nid in range(m_nodes):
        line = lines[6 + nid]
        toks = line.split(" ")
        if len(toks) < 3:
            raise SpecError(f"Too few tokens at node {nid}: {line!r}")
        parsed_id = parse_strict_uint(toks[0], f"node id at line {6 + nid + 1}")
        if parsed_id != nid:
            raise SpecError(f"Non-consecutive node id: expected {nid}, got {parsed_id}")
        rem_depth = parse_strict_uint(toks[1], f"node {nid} rem_depth")
        rule = toks[2]

        if rule in ("BASE0", "BASE1", "BASE2", "BASE3", "CAP"):
            if len(toks) != 3:
                raise SpecError(f"Rule {rule} at node {nid} takes no arguments, got {len(toks) - 3}")
            nodes.append(RefuteNode(nid=nid, rem_depth=rem_depth, rule=rule))
        elif rule == "BRANCH":
            if len(toks) < 5:
                raise SpecError(f"BRANCH at node {nid} missing K or items")
            k = parse_strict_uint(toks[3], f"node {nid} BRANCH K")
            if k < 1:
                raise SpecError(f"BRANCH K must be >= 1 at node {nid}, got {k}")
            if len(toks) != 4 + k:
                raise SpecError(
                    f"BRANCH at node {nid} declares K={k}, found {len(toks) - 4} items"
                )
            items: List[Tuple[Tuple[int, ...], Tuple[int, int], int]] = []
            for i in range(k):
                it = toks[4 + i]
                at_parts = it.split("@")
                if len(at_parts) != 2:
                    raise SpecError(f"Invalid BRANCH item syntax at node {nid} item {i}: {it!r}")
                arrow_parts = at_parts[1].split("->")
                if len(arrow_parts) != 2:
                    raise SpecError(f"Invalid BRANCH item syntax at node {nid} item {i}: {it!r}")
                g = parse_code(at_parts[0], p, c, f"node {nid} BRANCH item {i} guess")
                r = parse_feedback(arrow_parts[0], r_nt, f"node {nid} BRANCH item {i} feedback")
                cid = parse_strict_uint(arrow_parts[1], f"node {nid} BRANCH item {i} child")
                if cid >= nid:
                    raise SpecError(
                        f"Topological violation at node {nid}: BRANCH child {cid} is not < {nid}"
                    )
                items.append((g, r, cid))
            nodes.append(RefuteNode(nid=nid, rem_depth=rem_depth, rule=rule, branches=tuple(items)))
        elif rule == "ISO":
            if len(toks) != 6:
                raise SpecError(f"ISO at node {nid} requires 3 args, got {len(toks) - 3}")
            target_id = parse_strict_uint(toks[3], f"node {nid} ISO target")
            if target_id >= nid:
                raise SpecError(
                    f"Topological violation at node {nid}: ISO target {target_id} is not < {nid}"
                )
            if nodes[target_id].rule != "BRANCH":
                raise SpecError(
                    f"ISO at node {nid} targets non-BRANCH node {target_id} ({nodes[target_id].rule})"
                )
            sigma = parse_perm(toks[4], c, f"node {nid} ISO sigma")
            rho = parse_perm(toks[5], p, f"node {nid} ISO rho")
            nodes.append(
                RefuteNode(
                    nid=nid,
                    rem_depth=rem_depth,
                    rule=rule,
                    iso_target=target_id,
                    iso_sigma=sigma,
                    iso_rho=rho,
                )
            )
        else:
            raise SpecError(f"Unknown rule {rule!r} at node {nid}")

    return p, c, depth, root_id, nodes, sha256


def is_solv2(
    p: int,
    c: int,
    s_codes: Sequence[Tuple[int, ...]],
    s_masks: Sequence[int],
    history: Sequence[Tuple[Tuple[int, ...], Tuple[int, int]]],
    oracle: CapacityOracle,
) -> bool:
    """
    Returns True iff Solv_2(S) holds: there exists g in X such that all s in S
    produce pairwise distinct feedbacks f(g, s) (equivalently no r in R_nt has >=2 secrets).
    """
    m = len(s_codes)
    if m <= 2:
        return True
    if m > oracle.ub_cap(2, history):
        return False

    stab = HistoryStabilizer(p, c, [g for g, _ in history])
    reps = stab.orbit_representatives()
    stride = p + 1

    if p == 5:
        for g in reps:
            g0, g1, g2, g3, g4 = g
            gm = (1 << g0) | (1 << g1) | (1 << g2) | (1 << g3) | (1 << g4)
            seen = 0
            collision = False
            for idx in range(m):
                s0, s1, s2, s3, s4 = s_codes[idx]
                a = (g0 == s0) + (g1 == s1) + (g2 == s2) + (g3 == s3) + (g4 == s4)
                b = (gm & s_masks[idx]).bit_count() - a
                bit = 1 << (a * 6 + b)
                if seen & bit:
                    collision = True
                    break
                seen |= bit
            if not collision:
                return True
        return False

    for g in reps:
        gm = code_mask(g)
        seen = 0
        collision = False
        for idx in range(m):
            a, b = feedback_pair(g, gm, s_codes[idx], s_masks[idx])
            bit = 1 << (a * stride + b)
            if seen & bit:
                collision = True
                break
            seen |= bit
        if not collision:
            return True
    return False


def is_solv3(
    p: int,
    c: int,
    s_codes: Sequence[Tuple[int, ...]],
    s_masks: Sequence[int],
    history: Sequence[Tuple[Tuple[int, ...], Tuple[int, int]]],
    oracle: CapacityOracle,
) -> bool:
    """
    Returns True iff Solv_3(S) holds: there exists g in X such that for every
    r in R_nt, B = S cap C(g, r) satisfies Solv_2(B).
    """
    m = len(s_codes)
    if m <= 2:
        return True
    if m > oracle.ub_cap(3, history):
        return False

    stab = HistoryStabilizer(p, c, [g for g, _ in history])
    reps = stab.orbit_representatives()
    win = (p, 0)
    h_list = list(history)

    for g in reps:
        gm = code_mask(g)
        buckets: Dict[Tuple[int, int], List[int]] = {}
        for idx in range(m):
            r = feedback_pair(g, gm, s_codes[idx], s_masks[idx])
            if r == win:
                continue
            lst = buckets.get(r)
            if lst is None:
                buckets[r] = [idx]
            else:
                lst.append(idx)

        # Quick capacity filter first across all buckets
        all_ok = True
        need_check: List[Tuple[Tuple[int, int], List[int]]] = []
        for r, idxs in buckets.items():
            if len(idxs) <= 2:
                continue
            ext_h = h_list + [(g, r)]
            if len(idxs) > oracle.ub_cap(2, ext_h):
                all_ok = False
                break
            need_check.append((r, idxs))
        if not all_ok:
            continue

        # Check remaining buckets sorted largest-first
        need_check.sort(key=lambda kv: len(kv[1]), reverse=True)
        for r, idxs in need_check:
            b_codes = [s_codes[i] for i in idxs]
            b_masks = [s_masks[i] for i in idxs]
            ext_h = h_list + [(g, r)]
            if not is_solv2(p, c, b_codes, b_masks, ext_h, oracle):
                all_ok = False
                break
        if all_ok:
            return True
    return False


def verify_lower(path: Path, syntax_only: bool = False, skip_base3: bool = False) -> Dict[str, object]:
    t0 = time.perf_counter()
    p, c, depth, root_id, nodes, sha256 = parse_refute_cert(path)

    rule_counts: Dict[str, int] = {}
    for nd in nodes:
        rule_counts[nd.rule] = rule_counts.get(nd.rule, 0) + 1

    # Reachability audit (static DAG reachability from root_id)
    static_reachable: Set[int] = set()
    stack = [root_id]
    while stack:
        u = stack.pop()
        if u in static_reachable:
            continue
        static_reachable.add(u)
        nd = nodes[u]
        if nd.rule == "BRANCH":
            for _, _, cid in nd.branches:
                stack.append(cid)
        elif nd.rule == "ISO":
            stack.append(nd.iso_target)

    if syntax_only:
        elapsed = time.perf_counter() - t0
        return {
            "mode": "verify-lower-syntax-only",
            "status": "AUDIT_SYNTAX_OK",
            "file": str(path),
            "sha256": sha256,
            "p": p,
            "c": c,
            "depth": depth,
            "root": root_id,
            "nodes": len(nodes),
            "rule_counts": rule_counts,
            "unreachable_nodes": len(nodes) - len(static_reachable),
            "elapsed_s": elapsed,
        }

    oracle = CapacityOracle(p, c)
    t_cap0 = time.perf_counter()
    oracle.ensure_computed()
    cap_elapsed = time.perf_counter() - t_cap0

    verified: Dict[int, Tuple[int, FrozenSet[Tuple[int, ...]]]] = {}
    ambiguous_branches: Set[int] = set()
    visit_counts: Dict[str, int] = {
        "BASE0": 0,
        "BASE1": 0,
        "BASE2": 0,
        "BASE3": 0,
        "CAP": 0,
        "BRANCH": 0,
        "ISO": 0,
    }
    branch_visit_ids: Dict[int, int] = {}
    total_branch_items = 0
    base3_skipped_count = 0

    def check_node(
        nid: int,
        history: List[Tuple[Tuple[int, ...], Tuple[int, int]]],
        s_codes: Sequence[Tuple[int, ...]],
        d: int,
    ) -> None:
        nonlocal total_branch_items, base3_skipped_count
        nd = nodes[nid]
        if nd.rem_depth != d:
            raise SpecError(
                f"Node {nid} rem_depth={nd.rem_depth} does not match current remaining depth d={d}"
            )
        visit_counts[nd.rule] += 1

        if nd.rule == "BASE0":
            if d != 0 or len(s_codes) < 1:
                raise SpecError(f"BASE0 failed at node {nid}: d={d}, |S|={len(s_codes)}")
            return

        if nd.rule == "BASE1":
            if d != 1 or len(s_codes) < 2:
                raise SpecError(f"BASE1 failed at node {nid}: d={d}, |S|={len(s_codes)}")
            return

        if nd.rule == "CAP":
            ub = oracle.ub_cap(d, history)
            if len(s_codes) <= ub:
                raise SpecError(
                    f"CAP failed at node {nid}: d={d}, |S|={len(s_codes)} <= UB_cap={ub}"
                )
            return

        if nd.rule == "BASE2":
            if d != 2:
                raise SpecError(f"BASE2 failed at node {nid}: d={d} != 2")
            s_masks = [code_mask(x) for x in s_codes]
            if is_solv2(p, c, s_codes, s_masks, history, oracle):
                raise SpecError(f"BASE2 failed at node {nid}: Solv_2(S) is TRUE (|S|={len(s_codes)})")
            return

        if nd.rule == "BASE3":
            if d != 3:
                raise SpecError(f"BASE3 failed at node {nid}: d={d} != 3")
            if skip_base3:
                base3_skipped_count += 1
                return
            s_masks = [code_mask(x) for x in s_codes]
            if is_solv3(p, c, s_codes, s_masks, history, oracle):
                raise SpecError(f"BASE3 failed at node {nid}: Solv_3(S) is TRUE (|S|={len(s_codes)})")
            return

        if nd.rule == "ISO":
            if nd.iso_target in ambiguous_branches:
                raise SpecError(
                    f"ISO at node {nid} references BRANCH node {nd.iso_target} verified under multiple distinct states"
                )
            if nd.iso_target not in verified:
                raise SpecError(
                    f"ISO at node {nid} references target {nd.iso_target} not yet verified in DFS order"
                )
            d_target, s_target = verified[nd.iso_target]
            if d_target < d:
                raise SpecError(
                    f"ISO at node {nid}: d_target={d_target} < d={d}"
                )
            tau_s = {apply_tau(x, nd.iso_sigma, nd.iso_rho) for x in s_codes}
            if not s_target.issubset(tau_s):
                raise SpecError(
                    f"ISO failed at node {nid}: S_target (size {len(s_target)}) "
                    f"is not a subset of tau(S) (size {len(tau_s)})"
                )
            return

        if nd.rule == "BRANCH":
            if d < 1:
                raise SpecError(f"BRANCH at node {nid} requires d >= 1, got d={d}")
            branch_visit_ids[nid] = branch_visit_ids.get(nid, 0) + 1

            # 1. Complete orbit coverage under Stab(H)
            stab = HistoryStabilizer(p, c, [g for g, _ in history])
            reps = [g for g, _, _ in nd.branches]
            covered_all, covered_cnt, n_orbits = stab.verify_orbit_coverage(reps)
            if not covered_all:
                raise SpecError(
                    f"BRANCH orbit coverage incomplete at node {nid} (d={d}): "
                    f"covered {covered_cnt}/{oracle.n} codes across {n_orbits} distinct orbits"
                )

            # 2. Fast exact bit-sliced filtering for all children of this BRANCH node
            total_branch_items += len(nd.branches)
            bs = BitSlicedCandidates(p, c, s_codes)
            child_d = d - 1

            for g_i, r_i, cid_i in nd.branches:
                child_nd = nodes[cid_i]
                child_mask = bs.cell_mask(g_i, r_i)
                ext_h = history + [(g_i, r_i)]

                # Fast path for stateless leaf rules avoiding list extraction
                if child_nd.rule == "CAP":
                    if child_nd.rem_depth != child_d:
                        raise SpecError(
                            f"Node {cid_i} rem_depth={child_nd.rem_depth} != d={child_d}"
                        )
                    visit_counts["CAP"] += 1
                    cnt = child_mask.bit_count()
                    ub = oracle.ub_cap(child_d, ext_h)
                    if cnt <= ub:
                        raise SpecError(
                            f"CAP failed at node {cid_i} (via node {nid}, g={g_i}, r={r_i}): "
                            f"d={child_d}, |S|={cnt} <= UB_cap={ub}"
                        )
                elif child_nd.rule == "BASE0":
                    if child_nd.rem_depth != child_d:
                        raise SpecError(
                            f"Node {cid_i} rem_depth={child_nd.rem_depth} != d={child_d}"
                        )
                    visit_counts["BASE0"] += 1
                    if child_d != 0 or child_mask == 0:
                        raise SpecError(
                            f"BASE0 failed at node {cid_i}: d={child_d}, |S|={child_mask.bit_count()}"
                        )
                elif child_nd.rule == "BASE1":
                    if child_nd.rem_depth != child_d:
                        raise SpecError(
                            f"Node {cid_i} rem_depth={child_nd.rem_depth} != d={child_d}"
                        )
                    visit_counts["BASE1"] += 1
                    cnt = child_mask.bit_count()
                    if child_d != 1 or cnt < 2:
                        raise SpecError(
                            f"BASE1 failed at node {cid_i}: d={child_d}, |S|={cnt}"
                        )
                else:
                    child_codes = bs.extract_codes(child_mask)
                    check_node(cid_i, ext_h, child_codes, child_d)

            cur_state = (d, frozenset(s_codes))
            if nid in verified and verified[nid] != cur_state:
                ambiguous_branches.add(nid)
            else:
                verified[nid] = cur_state
            return

        raise SpecError(f"Unhandled rule {nd.rule!r} at node {nid}")

    check_node(root_id, [], oracle.codes, depth)
    elapsed = time.perf_counter() - t0
    shared_branches = {k: v for k, v in branch_visit_ids.items() if v > 1}

    status = "AUDIT_PARTIAL_BASE3_SKIPPED" if (skip_base3 and base3_skipped_count > 0) else "VERIFIED"
    return {
        "mode": "verify-lower" + (" (skip-base3)" if skip_base3 else ""),
        "status": status,
        "file": str(path),
        "sha256": sha256,
        "p": p,
        "c": c,
        "depth": depth,
        "root": root_id,
        "nodes": len(nodes),
        "rule_counts": rule_counts,
        "visit_counts": visit_counts,
        "total_branch_items": total_branch_items,
        "base3_skipped": base3_skipped_count,
        "shared_branch_nodes": shared_branches,
        "unreachable_nodes": len(nodes) - len(static_reachable),
        "cap_summary": {
            "N": oracle.n,
            "cap2_X": oracle.cap2_x,
            "cap3_X": oracle.cap3_x,
            "cap4_X": oracle.cap4_x,
            "cap5_ub_X": oracle.cap5_ub_x,
            "cap_elapsed_s": round(cap_elapsed, 4),
        },
        "elapsed_s": elapsed,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Clean-room SPEC.md verifier for ab-proof certificates."
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_up = sub.add_parser("verify-upper", help="Verify an AB_STRATEGY_CERT v1 file")
    p_up.add_argument("cert", type=Path)

    p_lo = sub.add_parser("verify-lower", help="Verify an AB_REFUTE_CERT v1 file")
    p_lo.add_argument("cert", type=Path)
    p_lo.add_argument(
        "--syntax-only",
        action="store_true",
        help="Audit file syntax, header, and DAG topological order only (does NOT verify claim)",
    )
    p_lo.add_argument(
        "--skip-base3",
        action="store_true",
        help="Verify syntax, capacities, CAP, orbit coverage, and all rules except BASE3 (partial audit only)",
    )

    args = parser.parse_args(argv)
    try:
        if args.cmd == "verify-upper":
            res = verify_upper(args.cert)
        else:
            res = verify_lower(args.cert, syntax_only=args.syntax_only, skip_base3=args.skip_base3)
    except SpecError as e:
        print(f"REJECTED: {e}", file=sys.stderr)
        return 1

    print(f"STATUS: {res['status']}")
    for k, v in res.items():
        if k == "status":
            continue
        if isinstance(v, float):
            print(f"  {k}: {v:.4f}")
        else:
            print(f"  {k}: {v}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
