#!/usr/bin/env python3
"""
Convert an interchange JSON strategy tree (e.g. ab5/out/xcheck/ab_5_10_upper_k7.json)
into `AB_STRATEGY_CERT v1` format defined in `ab-proof/SPEC.md`.
"""
import hashlib
import json
import sys
from pathlib import Path


def main():
    if len(sys.argv) != 4:
        print("Usage: import_upper_json.py <input.json> <output.strategy.cert> <meta.json>", file=sys.stderr)
        sys.exit(1)

    in_path = Path(sys.argv[1])
    out_path = Path(sys.argv[2])
    meta_path = Path(sys.argv[3])

    raw_in = in_path.read_bytes()
    in_sha = hashlib.sha256(raw_in).hexdigest()
    data = json.loads(raw_in.decode("utf-8"))

    p = int(data["p"])
    c = int(data["c"])
    depth = int(data["k"])
    upper = data["upper"]
    root = int(upper["root"])
    nodes = upper["nodes"]
    assert root == 0, f"expected root=0, got {root}"

    lines = [
        "AB_STRATEGY_CERT v1",
        f"P {p}",
        f"C {c}",
        f"DEPTH {depth}",
        f"NODES {len(nodes)}",
    ]

    for nid, node in enumerate(nodes):
        guess = node["guess"]
        assert len(guess) == p, f"node {nid} guess len mismatch"
        guess_csv = ",".join(str(int(x)) for x in guess)
        edges = node["edges"]
        # Sort edges deterministically by (A, B)
        sorted_edges = sorted(edges, key=lambda e: (int(e[0][0]), int(e[0][1])))
        parts = [str(nid), guess_csv, str(len(sorted_edges))]
        for (a, b), cid in sorted_edges:
            parts.append(f"{int(a)}A{int(b)}B:{int(cid)}")
        lines.append(" ".join(parts))

    lines.append("END")
    out_bytes = ("\n".join(lines) + "\n").encode("utf-8")
    out_sha = hashlib.sha256(out_bytes).hexdigest()

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(out_bytes)

    meta = {
        "p": p,
        "c": c,
        "depth": depth,
        "nodes": len(nodes),
        "provenance": "imported from interchange JSON (run ab-verifier verify-upper to verify output)",
        "source_path": str(in_path),
        "source_sha256": in_sha,
        "output_path": str(out_path),
        "output_sha256": out_sha,
    }
    meta_path.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
    print(f"WROTE {out_path} ({len(nodes)} nodes, {len(out_bytes)} B, sha256={out_sha})")


if __name__ == "__main__":
    main()
