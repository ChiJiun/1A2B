#!/usr/bin/env python3
"""
cert_to_lean.py
===============
Deterministic certificate-to-Lean-4 compiler.
1. Independently validates the JSON certificate bundle using verify_ab.py.
2. Normalizes upper/lower certificates into ABVerify's RawUpperCert / RawLowerCert AST.
3. Emits a self-contained Lean 4 theorem file proving:
   - Upper bound:  ∃ strategy : Strategy p c, ∀ secret : Code p c, solvesWithin strategy secret k
   - Lower bound:  ∀ strategy : Strategy p c, ∃ secret : Code p c, ¬ solvesWithin strategy secret (k - 1)
   - Exact theorem: AB p c = k  (and `ab_exact : AB 5 9 = k` for AB(5,9)).
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any, Dict, List

import verify_ab as v


def fmt_nat_list(xs: List[int] | tuple[int, ...]) -> str:
    return "[" + ", ".join(str(int(x)) for x in xs) + "]"


def fmt_score(sc: v.Score) -> str:
    return f"({sc[0]}, {sc[1]})"


def emit_upper_lean(p: int, c: int, raw_upper: Dict[str, Any]) -> str:
    root, nodes = v.normalize_upper_cert(p, c, raw_upper)
    lines = ["{", f"  root := {root}", "  nodes := ["]
    for idx, (g, edges) in enumerate(nodes):
        edge_strs = [f"({fmt_score(sc)}, {child})" for sc, child in sorted(edges.items())]
        comma = "," if idx + 1 < len(nodes) else ""
        lines.append(
            f"    {{ guess := {fmt_nat_list(g)}, edges := [{', '.join(edge_strs)}] }}{comma}"
        )
    lines.append("  ]")
    lines.append("}")
    return "\n".join(lines)


def fmt_guess_reason(p: int, c: int, reason: Dict[str, Any]) -> str:
    rtype = reason["type"]
    if rtype == "cap_leaf":
        sc = v.parse_score(reason["score"], p)
        return f".capLeaf {fmt_score(sc)}"
    if rtype == "collision_pair":
        return f".collisionPair {int(reason['i1'])} {int(reason['i2'])}"
    if rtype == "child_ref":
        sc = v.parse_score(reason["score"], p)
        ref_idx = int(reason.get("ref_idx", reason.get("refIdx")))
        pi = v.parse_perm(reason.get("pi", list(range(p))), p)
        tau = v.parse_perm(reason.get("tau", list(range(c))), c)
        return f".childRef {fmt_score(sc)} {ref_idx} {fmt_nat_list(pi)} {fmt_nat_list(tau)}"
    raise ValueError(f"Unsupported guess reason: {rtype}")


def emit_lower_lean(p: int, c: int, raw_lower: Dict[str, Any]) -> str:
    raw_nodes = raw_lower["nodes"]
    root_idx = int(raw_lower.get("root_idx", raw_lower.get("rootIdx", len(raw_nodes) - 1)))
    lines = ["{", f"  rootIdx := {root_idx}", "  nodes := ["]
    for idx, rnode in enumerate(raw_nodes):
        ndepth = int(rnode["depth"])
        use_all = bool(rnode.get("use_all_codes", rnode.get("useAllCodes", False)))
        if use_all:
            cands_str = "[]"
        else:
            raw_cands = rnode.get("candidates", rnode.get("rawCandidates"))
            parsed_cands = [v.parse_code(rc, p, c) for rc in raw_cands]
            cands_str = "[" + ", ".join(fmt_nat_list(cd) for cd in parsed_cands) + "]"

        rule = rnode["rule"]
        rtype = rule["type"]
        if rtype == "empty_depth":
            rule_str = ".emptyDepth"
        elif rtype == "cap_bound":
            rule_str = ".capBound"
        elif rtype == "subsumed":
            ref_idx = int(rule.get("ref_idx", rule.get("refIdx")))
            pi = v.parse_perm(rule.get("pi", list(range(p))), p)
            tau = v.parse_perm(rule.get("tau", list(range(c))), c)
            rule_str = f".subsumed {ref_idx} {fmt_nat_list(pi)} {fmt_nat_list(tau)}"
        elif rtype == "all_guesses_cap_bound":
            rule_str = ".allGuessesCapBound"
        elif rtype == "branch_guesses":
            rep_parts = []
            for rep in rule.get("reps", []):
                g_rep = v.parse_code(rep["guess"], p, c)
                sc_rep = v.parse_score(rep["score"], p)
                rsn = fmt_guess_reason(p, c, rep["reason"])
                rep_parts.append(f"({fmt_nat_list(g_rep)}, {fmt_score(sc_rep)}, {rsn})")
            entry_parts = []
            for ent in rule.get("entries", []):
                g_ent = v.parse_code(ent["guess"], p, c)
                if ent["type"] == "direct":
                    rsn = fmt_guess_reason(p, c, ent["reason"])
                    entry_parts.append(f".direct {fmt_nat_list(g_ent)} ({rsn})")
                elif ent["type"] == "orbit_sym":
                    rep_idx = int(ent.get("rep_idx", ent.get("repIdx")))
                    pi = v.parse_perm(ent.get("pi", list(range(p))), p)
                    tau = v.parse_perm(ent.get("tau", list(range(c))), c)
                    entry_parts.append(
                        f".orbitSym {fmt_nat_list(g_ent)} {rep_idx} {fmt_nat_list(pi)} {fmt_nat_list(tau)}"
                    )
            rule_str = (
                f".branchGuesses [{', '.join(rep_parts)}] [{', '.join(entry_parts)}]"
            )
        else:
            raise ValueError(f"Unsupported rule type: {rtype}")

        comma = "," if idx + 1 < len(raw_nodes) else ""
        use_all_lit = "true" if use_all else "false"
        lines.extend([
            "    {",
            f"      depth := {ndepth}",
            f"      useAllCodes := {use_all_lit}",
            f"      rawCandidates := {cands_str}",
            f"      rule := {rule_str}",
            f"    }}{comma}",
        ])
    lines.append("  ]")
    lines.append("}")
    return "\n".join(lines)


def generate_lean_module(bundle: Dict[str, Any], mode: str = "kernel") -> str:
    summary = v.verify_bundle(bundle)
    if "exact_AB" not in summary:
        raise ValueError("Bundle must contain both verified 'upper' and 'lower' certificates")

    p = int(bundle["p"])
    c = int(bundle["c"])
    k = int(summary["exact_AB"])
    proof_term = "rfl" if mode == "kernel" else "by native_decide"
    tcb_note = (
        "Pure Lean 4 kernel reduction (`rfl` — NO `native_decide` trust assumption)."
        if mode == "kernel"
        else "Evaluated via `native_decide` (adds Lean 4 compiler/runtime evaluation of boolean checker to TCB)."
    )

    upper_src = emit_upper_lean(p, c, bundle["upper"])
    lower_src = emit_lower_lean(p, c, bundle["lower"])
    tag = f"{p}_{c}"

    extra_alias = ""
    if p == 5 and c == 9:
        extra_alias = f"\ntheorem ab_exact : AB 5 9 = {k} := ab_5_9_exact\n"

    return f"""/-
  Auto-generated by cert_to_lean.py after passing independent verify_ab.py audit.
  Instance: AB({p}, {c}) = {k}   (Secrets P({c}, {p}) = {summary['P(c,p)']})
  TCB Mode: {tcb_note}
-/

import ABVerify.Certificate

namespace ABVerify.Generated.AB_{tag}

open ABVerify

def upperCert : RawUpperCert :=
{upper_src}

def lowerCert : RawLowerCert :=
{lower_src}

theorem ab_{tag}_upper :
    ∃ strategy : Strategy {p} {c}, ∀ secret : Code {p} {c}, solvesWithin strategy secret {k} :=
  checkUpper_sound upperCert ({proof_term})

theorem ab_{tag}_lower :
    ∀ strategy : Strategy {p} {c}, ∃ secret : Code {p} {c}, ¬ solvesWithin strategy secret {k - 1} :=
  checkLower_sound lowerCert ({proof_term})

theorem ab_{tag}_exact : AB {p} {c} = {k} :=
  ab_eq_of_bounds (by omega) ab_{tag}_upper ab_{tag}_lower
{extra_alias}
end ABVerify.Generated.AB_{tag}
"""


def main() -> int:
    ap = argparse.ArgumentParser(description="Compile verified AB(p,c) JSON cert to Lean 4 theorem.")
    ap.add_argument("cert_json", type=Path)
    ap.add_argument("-o", "--out", type=Path, required=True)
    ap.add_argument("--mode", choices=["kernel", "native"], default="native")
    args = ap.parse_args()

    bundle = json.loads(args.cert_json.read_text(encoding="utf-8"))
    lean_code = generate_lean_module(bundle, mode=args.mode)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(lean_code, encoding="utf-8")
    print(f"[OK] Wrote Lean 4 theorem module to {args.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
