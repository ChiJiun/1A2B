#!/usr/bin/env python3
"""Generate Lean-checkable CAP3 child branches from the C++ profile.

The C++ profile is only a witness-data generator. Lean checks each child candidate
set against its history, every >237 response bucket, and every history-stabilizing
symmetry witness covering all 30,240 legal guesses.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass, field
from itertools import permutations
from pathlib import Path

P, C = 5, 10
ROOT = tuple(range(P))


@dataclass
class Child:
    index: int
    outer: tuple[int, ...]
    outer_score: int
    candidates: list[tuple[int, ...]] = field(default_factory=list)
    rows: list[tuple[tuple[int, ...], int, int]] = field(default_factory=list)
    witness_ids: list[list[int]] = field(default_factory=list)
    group_size: int = 0
    profile_minmax: int = 0


def legal_codes() -> list[tuple[int, ...]]:
    codes: list[tuple[int, ...]] = [()]
    for _ in range(P):
        codes = [(x,) + tail for tail in codes for x in range(C) if x not in tail]
    return codes


def parse_digits(s: str) -> tuple[int, ...]:
    if len(s) != P or not s.isdigit():
        raise ValueError(f"expected a {P}-digit code, got {s!r}")
    return tuple(int(ch) for ch in s)


def parse_profile(path: Path) -> dict[int, Child]:
    children: dict[int, Child] = {}
    current: Child | None = None
    for line in path.read_text().splitlines():
        parts = line.split()
        if not parts:
            continue
        if parts[0] == "CHILD":
            if current is not None:
                raise ValueError("nested CHILD record")
            current = Child(
                index=int(parts[1]),
                outer=parse_digits(parts[3]),
                outer_score=int(parts[5]),
                group_size=int(parts[9]),
            )
            expected_candidates = int(parts[7])
            expected_reps = int(parts[11])
            current.profile_minmax = -expected_candidates
            current.rows.append(((), -expected_reps, 0))
        elif parts[0] == "CAND":
            if current is None:
                raise ValueError("CAND outside CHILD")
            current.candidates.append(parse_digits(parts[1]))
        elif parts[0] == "ROW":
            if current is None:
                raise ValueError("ROW outside CHILD")
            current.rows.append((parse_digits(parts[1]), int(parts[2]), int(parts[3])))
        elif parts[0] == "END":
            if current is None or int(parts[1]) != current.index:
                raise ValueError("mismatched END record")
            minmax = int(parts[3])
            expected_candidates = -current.profile_minmax
            expected_reps = -current.rows[0][1]
            current.rows = current.rows[1:]
            if len(current.candidates) != expected_candidates:
                raise ValueError(f"child {current.index}: candidate count mismatch")
            if len(current.rows) != expected_reps:
                raise ValueError(f"child {current.index}: row count mismatch")
            if minmax <= 237 or any(count <= 237 for _, _, count in current.rows):
                raise ValueError(f"child {current.index}: static profile does not clear 237")
            current.profile_minmax = minmax
            children[current.index] = current
            current = None
    if current is not None:
        raise ValueError("unterminated CHILD record")
    if set(children) != set(range(1, 36)):
        raise ValueError(f"expected child indexes 1..35, got {sorted(children)}")
    return children


def parse_witness_profile(path: Path, children: dict[int, Child]) -> None:
    positions = {index: 0 for index in children}
    for line in path.read_text().splitlines():
        parts = line.split()
        if not parts:
            continue
        if parts[0] != "WITNESS" or len(parts) < 7:
            raise ValueError(f"malformed witness record: {line[:120]!r}")
        index = int(parts[1])
        if index not in children:
            raise ValueError(f"witness record for unknown child {index}")
        child = children[index]
        position = positions[index]
        if position >= len(child.rows):
            raise ValueError(f"child {index}: too many witness rows")
        guess, score, _ = child.rows[position]
        if parse_digits(parts[2]) != guess or int(parts[3]) != score:
            raise ValueError(f"child {index}: witness record does not match representative row {position}")
        if int(parts[4]) <= 237:
            raise ValueError(f"child {index}: selected bucket metadata does not clear 237")
        count = int(parts[5])
        ids = [int(value) for value in parts[6:]]
        if count != 238 or len(ids) != count:
            raise ValueError(f"child {index}: expected exactly 238 witness IDs, got {len(ids)}")
        if ids != sorted(set(ids)):
            raise ValueError(f"child {index}: witness IDs are not strictly increasing")
        child.witness_ids.append(ids)
        positions[index] += 1
    incomplete = {index: positions[index] for index, child in children.items()
                  if positions[index] != len(child.rows)}
    if incomplete:
        raise ValueError(f"witness profile is incomplete: {incomplete}")


def map_code(code: tuple[int, ...], symmetry: tuple[tuple[int, ...], tuple[int, ...]]) -> tuple[int, ...]:
    pi, tau = symmetry
    return tuple(tau[code[pi[i]]] for i in range(P))


def stabilizer(outer: tuple[int, ...]) -> list[tuple[tuple[int, ...], tuple[int, ...]]]:
    syms = []
    for rho in permutations(range(P)):
        pi = tuple(rho.index(i) for i in range(P))
        for free_image in permutations(range(P, C)):
            tau = tuple(rho) + tuple(free_image)
            sym = (pi, tau)
            if map_code(ROOT, sym) == ROOT and map_code(outer, sym) == outer:
                syms.append(sym)
    return syms


def witness_data(child: Child, codes: list[tuple[int, ...]]):
    syms = stabilizer(child.outer)
    if len(syms) != child.group_size:
        raise ValueError(f"child {child.index}: stabilizer size mismatch")
    orbit_reps = [guess for guess, _, _ in child.rows]
    if len(set(orbit_reps)) != len(orbit_reps):
        raise ValueError(f"child {child.index}: duplicate profile representatives")
    codes_set = set(codes)
    witness_by_code: dict[tuple[int, ...], tuple[int, int]] = {}
    for rep_idx, code in enumerate(orbit_reps):
        if code not in codes_set:
            raise ValueError(f"child {child.index}: invalid representative {code}")
        for sym_idx, sym in enumerate(syms):
            image = map_code(code, sym)
            witness_by_code.setdefault(image, (rep_idx, sym_idx))
    if set(witness_by_code) != codes_set:
        raise ValueError(f"child {child.index}: symmetry table does not cover all codes")

    refs = [witness_by_code[code] for code in codes]
    used = sorted({sym_idx for _, sym_idx in refs})
    remap = {old: new for new, old in enumerate(used)}
    compact_syms = [syms[old] for old in used]
    refs = [(rep_idx, remap[sym_idx]) for rep_idx, sym_idx in refs]
    return compact_syms, refs


def lean_list(values) -> str:
    return "[" + ", ".join(str(v) for v in values) + "]"


def witness_append_proof(
    check_names: list[str], row_names: list[str], ids_names: list[str], history_name: str
) -> str:
    if not check_names or len(check_names) != len(row_names) or len(check_names) != len(ids_names):
        raise ValueError("witness checks, row lists, and ID lists must have matching nonzero lengths")

    def append_expr(names: list[str]) -> str:
        if len(names) == 1:
            return names[0]
        return f"({names[0]} ++ {append_expr(names[1:])})"

    def build(index: int) -> str:
        checked = check_names[index]
        if index + 1 == len(check_names):
            return checked
        rows_tail = append_expr(row_names[index + 1 :])
        ids_tail = append_expr(ids_names[index + 1 :])
        return (
            "(checkAb510Cap3WitnessRows_append_of_true "
            f"(h := {history_name}) (rows1 := {row_names[index]}) "
            f"(rows2 := {rows_tail}) (ids1 := {ids_names[index]}) "
            f"(ids2 := {ids_tail}) {checked} {build(index + 1)})"
        )

    return build(0)


def emit_branch(
    child: Child,
    out_dir: Path,
    codes: list[tuple[int, ...]],
    orbit_chunk_size: int,
    bucket_chunk_size: int,
) -> None:
    prefix = f"ab510Cap3ChildWitness{child.index}"
    name = lambda suffix: f"{prefix}{suffix}"
    orbit_syms, witness_refs = witness_data(child, codes)
    orbit_chunks = [
        (start, witness_refs[start : start + orbit_chunk_size])
        for start in range(0, len(witness_refs), orbit_chunk_size)
    ]
    bucket_chunks = [
        (start, min(bucket_chunk_size, len(child.rows) - start))
        for start in range(0, len(child.rows), bucket_chunk_size)
    ]
    row_part_groups = [
        list(range(start, min(start + 2, len(bucket_chunks))))
        for start in range(0, len(bucket_chunks), 2)
    ]

    # Data module: candidate secrets, representative guesses/scores, typed symmetries,
    # and witness indexes. Expensive checker computations live in small modules below.
    data = [
        f"/- Generated by ab-proof/reference/generate_ab510_cap3_children_lean.py. -/",
        "import ABVerify.AB510Cap3BranchWitness",
        "",
        "set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 0",
        "",
        "namespace ABVerify",
        "",
        f"def {name('OuterRaw')} : List Nat := {lean_list(child.outer)}",
        f"def {name('OuterScore')} : Score := ({child.outer_score // 6}, {child.outer_score % 6})",
        f"def {name('History')} : History 5 10 :=",
        f"  match parseCode 5 10 [0, 1, 2, 3, 4], parseCode 5 10 {name('OuterRaw')} with",
        f"  | some root, some g => [(root, (0, 2)), (g, {name('OuterScore')})]",
        "  | _, _ => []",
        "",
        f"def {name('RawCandidates')} : List (List Nat) := [",
    ]
    data.extend(
        "  " + lean_list(code) + ("," if i + 1 < len(child.candidates) else "")
        for i, code in enumerate(child.candidates)
    )
    data.extend([
        "]",
        f"def {name('Candidates')} : List (Code 5 10) :=",
        f"  (parseCandidateList 5 10 {name('RawCandidates')}).getD []",
        "",
        f"def {name('RawReps')} : List (List Nat) := [",
    ])
    data.extend(
        "  " + lean_list(guess) + ("," if i + 1 < len(child.rows) else "")
        for i, (guess, _, _) in enumerate(child.rows)
    )
    data.extend([
        "]",
        f"def {name('ParsedReps')} : List (Code 5 10) :=",
        f"  (parseCandidateList 5 10 {name('RawReps')}).getD []",
        "",
        f"def {name('Scores')} : List Score := [",
    ])
    data.extend(
        f"  ({score // 6}, {score % 6})" + ("," if i + 1 < len(child.rows) else "")
        for i, (_, score, _) in enumerate(child.rows)
    )
    data.extend([
        "]",
        "",
    ])
    for chunk_no, (start, count) in enumerate(bucket_chunks):
        data.extend([
            f"def {name(f'RowsChunk{chunk_no}')} : List (Code 5 10 × Score) :=",
            f"  ((({name('ParsedReps')}.drop {start}).take {count}).zip",
            f"    (({name('Scores')}.drop {start}).take {count}))",
            "",
        ])
    data.extend([
        f"def {name('Rows')} : List (Code 5 10 × Score) :=",
        "  " + " ++\n  ".join(name(f"RowsChunk{i}") for i in range(len(bucket_chunks))),
        "",
    ])
    data.extend([
        f"def {name('Reps')} : List (Code 5 10) := {name('Rows')}.map Prod.fst",
        "",
    ])

    for sym_idx, (pi, tau) in enumerate(orbit_syms):
        data.extend([
            f"def {name(f'RawSym{sym_idx}')} : List Nat × List Nat :=",
            f"  ({lean_list(pi)}, {lean_list(tau)})",
            f"def {name(f'Sym{sym_idx}')} : GameSym 5 10 :=",
            f"  (parseRawGameSym (p := 5) (c := 10) {name(f'RawSym{sym_idx}')}).getD",
            "    (FinPerm.id 5, FinPerm.id 10)",
            "",
        ])

    data.extend(["end ABVerify", ""])
    (out_dir / f"{prefix}Data.lean").write_text("\n".join(data))

    orbit_module_names = []
    for chunk_no, (start, refs) in enumerate(orbit_chunks):
        mod = f"{prefix}OrbitChunk{chunk_no}"
        orbit_module_names.append(mod)
        chunk_source = [
            f"/- Generated by ab-proof/reference/generate_ab510_cap3_children_lean.py. -/",
            f"import ABVerify.{prefix}Data",
            "",
            "set_option maxRecDepth 1000000",
            "set_option maxHeartbeats 0",
            "",
            "namespace ABVerify",
            "",
            f"def {name(f'WitnessChunk{chunk_no}')} : List (SymOrbitWitness 5 10) := [",
        ]
        chunk_source.extend(
            f"  ⟨{rep_idx}, {name(f'Sym{sym_idx}')}⟩" + ("," if i + 1 < len(refs) else "")
            for i, (rep_idx, sym_idx) in enumerate(refs)
        )
        chunk_source.extend([
            "]",
            "",
            f"def {name(f'CoverageChunk{chunk_no}')} : List (Code 5 10 × SymOrbitWitness 5 10) :=",
            f"  (((allCodes 5 10).drop {start}).take {len(refs)}).zip {name(f'WitnessChunk{chunk_no}')}",
            "",
            f"theorem {name(f'OrbitChunk{chunk_no}Checked')} :",
            f"    checkSymOrbitPairs {name('History')} {name('Rows').replace('Rows', 'Reps')} {name(f'CoverageChunk{chunk_no}')} = true := by decide",
            "",
            "end ABVerify",
            "",
        ])
        (out_dir / f"{mod}.lean").write_text("\n".join(chunk_source))

    bucket_module_names = []
    for chunk_no, (start, count) in enumerate(bucket_chunks):
        mod = f"{prefix}BucketChunk{chunk_no}"
        bucket_module_names.append(mod)
        ids = child.witness_ids[start : start + count]
        chunk_source = [
            f"/- Generated by ab-proof/reference/generate_ab510_cap3_children_lean.py. -/",
            f"import ABVerify.{prefix}Data",
            "",
            "set_option maxRecDepth 1000000",
            "set_option maxHeartbeats 0",
            "",
            "namespace ABVerify",
            "",
            f"def {name(f'WitnessIdsChunk{chunk_no}')} : List (List Nat) := [",
        ]
        chunk_source.extend(
            "  " + lean_list(row) + ("," if i + 1 < len(ids) else "")
            for i, row in enumerate(ids)
        )
        chunk_source.extend([
            "]",
            "",
            f"theorem {name(f'BucketChunk{chunk_no}Checked')} :",
            f"    checkAb510Cap3WitnessRows {name('History')} {name(f'RowsChunk{chunk_no}')} {name(f'WitnessIdsChunk{chunk_no}')} = true := by decide",
            "",
            "end ABVerify",
            "",
        ])
        (out_dir / f"{mod}.lean").write_text("\n".join(chunk_source))

    row_part_module_names = []
    for part_no, chunk_indices in enumerate(row_part_groups):
        mod = f"{prefix}WitnessRowsPart{part_no}"
        row_part_module_names.append(mod)
        rows_expr = " ++ ".join(name(f"RowsChunk{i}") for i in chunk_indices)
        ids_expr = " ++ ".join(name(f"WitnessIdsChunk{i}") for i in chunk_indices)
        row_part = [
            f"/- Generated by ab-proof/reference/generate_ab510_cap3_children_lean.py. -/",
            f"import ABVerify.{prefix}Data",
        ]
        row_part.extend(f"import ABVerify.{prefix}BucketChunk{i}" for i in chunk_indices)
        row_part.extend([
            "",
            "set_option maxRecDepth 1000000",
            "set_option maxHeartbeats 0",
            "",
            "namespace ABVerify",
            "",
            f"def {name(f'RowsPart{part_no}')} : List (Code 5 10 × Score) :=",
            f"  {rows_expr}",
            f"def {name(f'WitnessIdsPart{part_no}')} : List (List Nat) :=",
            f"  {ids_expr}",
            "",
            f"theorem {name(f'WitnessRowsPart{part_no}Checked')} :",
            f"    checkAb510Cap3WitnessRows {name('History')} {name(f'RowsPart{part_no}')} {name(f'WitnessIdsPart{part_no}')} = true := by",
            "  change checkAb510Cap3WitnessRows " + name("History") + " (" + rows_expr + ") (" + ids_expr + ") = true",
            "  exact " + witness_append_proof(
                [name(f"BucketChunk{i}Checked") for i in chunk_indices],
                [name(f"RowsChunk{i}") for i in chunk_indices],
                [name(f"WitnessIdsChunk{i}") for i in chunk_indices],
                name("History"),
            ),
            "",
            "end ABVerify",
            "",
        ])
        (out_dir / f"{mod}.lean").write_text("\n".join(row_part))

    row_aggregator = [
        f"/- Generated by ab-proof/reference/generate_ab510_cap3_children_lean.py. -/",
        f"import ABVerify.{prefix}Data",
    ]
    row_aggregator.extend(f"import ABVerify.{mod}" for mod in row_part_module_names)
    rows_parts = " ++ ".join(name(f"RowsPart{i}") for i in range(len(row_part_groups)))
    ids_parts = " ++ ".join(name(f"WitnessIdsPart{i}") for i in range(len(row_part_groups)))
    row_aggregator.extend([
        "",
        "set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 0",
        "",
        "namespace ABVerify",
        "",
        f"def {name('WitnessIds')} : List (List Nat) :=",
        "  " + ids_parts,
        "",
        f"theorem {name('WitnessRowsChecked')} :",
        f"    checkAb510Cap3WitnessRows {name('History')} {name('Rows')} {name('WitnessIds')} = true := by",
        "  have hRows : " + name("Rows") + " = (" + rows_parts + ") := by",
        "    simp [" + ", ".join([
            name("Rows"), "List.append_assoc",
            *[name(f"RowsPart{i}") for i in range(len(row_part_groups))],
        ]) + "]",
        "  rw [hRows]",
        "  change checkAb510Cap3WitnessRows " + name("History") + " (" + rows_parts + ") (" + ids_parts + ") = true",
        "  exact " + witness_append_proof(
            [name(f"WitnessRowsPart{i}Checked") for i in range(len(row_part_groups))],
            [name(f"RowsPart{i}") for i in range(len(row_part_groups))],
            [name(f"WitnessIdsPart{i}") for i in range(len(row_part_groups))],
            name("History"),
        ),
        "",
        "end ABVerify",
        "",
    ])
    (out_dir / f"{prefix}WitnessRows.lean").write_text("\n".join(row_aggregator))

    aggregator = [
        f"/- Generated by ab-proof/reference/generate_ab510_cap3_children_lean.py. -/",
        f"import ABVerify.{prefix}Data",
        "import ABVerify.AB510Cap3CoveragePartition",
        f"import ABVerify.{prefix}WitnessRows",
    ]
    aggregator.extend(f"import ABVerify.{mod}" for mod in orbit_module_names)
    aggregator.extend([
        "",
        "set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 0",
        "",
        "namespace ABVerify",
        "",
        f"def {name('Coverage')} : List (Code 5 10 × SymOrbitWitness 5 10) :=",
        "  " + " ++\n  ".join(name(f"CoverageChunk{i}") for i in range(len(orbit_chunks))),
        "",
        f"def {name('CoverageChunkSizes')} : List Nat := " +
        "[" + ", ".join(str(len(refs)) for _, refs in orbit_chunks) + "]",
        "",
    ])
    for chunk_no, (start, refs) in enumerate(orbit_chunks):
        aggregator.extend([
            f"theorem {name(f'CoverageChunk{chunk_no}CodesEq')} :",
            f"    {name(f'CoverageChunk{chunk_no}')}.map Prod.fst =",
            f"      ((allCodes 5 10).drop {start}).take {len(refs)} := by",
            f"  unfold {name(f'CoverageChunk{chunk_no}')}",
            f"  exact ab510Cap3ZipSliceCodesEq (allCodes 5 10) {name(f'WitnessChunk{chunk_no}')} {start} {len(refs)} (by rfl)",
            "",
        ])
    aggregator.extend([
        f"theorem {name('CoverageCodesEq')} :",
        f"    {name('Coverage')}.map Prod.fst = allCodes 5 10 := by",
        "  have hChunks :",
        f"      {name('Coverage')}.map Prod.fst =",
        f"        ab510Cap3SlicesBySizes (allCodes 5 10) {name('CoverageChunkSizes')} := by",
        "    simp [" + ", ".join([name("Coverage"), name("CoverageChunkSizes"),
                "List.map_append", "ab510Cap3SlicesBySizes", "List.drop_drop", "List.append_assoc"] +
                [name(f"CoverageChunk{i}CodesEq") for i in range(len(orbit_chunks))]) + "]",
        "  have hCodeCount : (allCodes 5 10).length = 30240 := by",
        "    rw [length_allCodes]",
        "    rfl",
        f"  have hTail : (allCodes 5 10).drop ({name('CoverageChunkSizes')}.sum) = [] := by",
        "    apply List.eq_nil_of_length_eq_zero",
        f"    simp [List.length_drop, hCodeCount, {name('CoverageChunkSizes')}]",
        "  calc",
        f"    {name('Coverage')}.map Prod.fst =",
        f"        ab510Cap3SlicesBySizes (allCodes 5 10) {name('CoverageChunkSizes')} := hChunks",
        "    _ = allCodes 5 10 := by",
        f"      simpa [hTail] using ab510Cap3SlicesBySizesAppendDrop (allCodes 5 10) {name('CoverageChunkSizes')}",
        "",
        f"theorem {name('OrbitCoverageChecked')} :",
        f"    checkSymOrbitPairs {name('History')} {name('Reps')} {name('Coverage')} = true := by",
        "  simp [" + ", ".join([name("Coverage"), "checkSymOrbitPairs_append"] +
                [name(f"OrbitChunk{i}Checked") for i in range(len(orbit_chunks))]) + "]",
        "",
        f"theorem {name('BranchChecked')} :",
        f"    checkAb510Cap3BranchWithWitnesses {name('History')} {name('Rows')} {name('Coverage')} {name('WitnessIds')} = true := by",
        "  unfold checkAb510Cap3BranchWithWitnesses",
        "  simp only [Bool.and_eq_true, decide_eq_true_eq]",
        f"  exact ⟨{name('CoverageCodesEq')}, {name('OrbitCoverageChecked')}, {name('WitnessRowsChecked')}⟩",
        "",
        f"theorem {name('Refutation')} :",
        f"    ¬ SolvableSet (contextualCandidateSet {name('History')}) 4 := by",
        f"  exact checkAb510Cap3BranchWithWitnesses_sound {name('BranchChecked')}",
        "",
        "end ABVerify",
        "",
        "#print axioms ABVerify." + name("Refutation"),
        "",
    ])
    (out_dir / f"{prefix}.lean").write_text("\n".join(aggregator))

    print(
        f"child={child.index} candidates={len(child.candidates)} reps={len(child.rows)} "
        f"used_symmetries={len(orbit_syms)} minmax={child.profile_minmax} "
        f"orbit_chunks={len(orbit_chunks)} witness_rows={len(child.witness_ids)} "
        f"bucket_chunks={len(bucket_chunks)}"
    )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("profile", type=Path)
    parser.add_argument("witness_profile", type=Path)
    parser.add_argument("output_lean_dir", type=Path)
    parser.add_argument("--branches", type=int, nargs="*", default=list(range(1, 36)))
    parser.add_argument("--orbit-chunk-size", type=int, default=3024)
    parser.add_argument("--bucket-chunk-size", type=int, default=128)
    args = parser.parse_args()
    if args.orbit_chunk_size <= 0 or args.bucket_chunk_size <= 0:
        raise SystemExit("chunk sizes must be positive")
    children = parse_profile(args.profile)
    parse_witness_profile(args.witness_profile, children)
    codes = legal_codes()
    if len(codes) != 30240:
        raise SystemExit(f"unexpected legal-code count: {len(codes)}")
    args.output_lean_dir.mkdir(parents=True, exist_ok=True)
    for index in args.branches:
        if index not in children:
            raise SystemExit(f"unknown branch index {index}")
        emit_branch(children[index], args.output_lean_dir, codes,
                    args.orbit_chunk_size, args.bucket_chunk_size)


if __name__ == "__main__":
    main()
