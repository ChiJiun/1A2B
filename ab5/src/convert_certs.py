#!/usr/bin/env python3
"""Format converters used for the cross-checks between the toolchains in this repository.

  tree2json  P C K TREE OUT.json    ab5/ab59 strategy tree -> JSON bundle for ab-independent-verifier/verify_ab.py
  tree2commas TREE OUT.txt          the same tree with guesses written as comma-separated symbols (needed for c >= 10
                                    by verifier/verify.cpp, whose one-character form only covers symbols 1..9)
  cert2refuted CERT OUT.cert [commas]
                                    ab5 refutation log -> only the blocks that end in REFUTED (the layout that
                                    `abverify lower` reads); with `commas`, guesses become comma-separated symbols
  abproof2tree CERT OUT.txt         ab-proof AB_STRATEGY_CERT v1 -> ab5 tree format (for ab5/src/verify_strategy.py)

Symbols: ab5/ab59 files write symbol s in 1..c as one character (1..9, then A=10, B=11, ...);
ab-proof and verify_ab.py use 0-based integers. The conversions change notation only.
"""
import json, re, sys


def sym(ch):                      # one-character symbol -> 1-based integer
    return int(ch) if ch.isdigit() else ord(ch) - ord("A") + 10


def commas(code):
    return ",".join(str(sym(ch)) for ch in code)


def rows(path):
    return [l.split() for l in open(path) if l.strip() and not l.startswith("#")]


def tree2json(p, c, k, tree, out):
    r = rows(tree)
    idx = {int(x[0]): i for i, x in enumerate(r)}
    nodes = []
    for x in r:
        edges = []
        for t in x[4:]:
            resp, child = t.split(":")
            m = re.fullmatch(r"(\d+)A(\d+)B", resp)
            edges.append([[int(m.group(1)), int(m.group(2))], idx[int(child)]])
        nodes.append({"guess": [sym(ch) - 1 for ch in x[2]], "edges": edges})
    json.dump({"p": p, "c": c, "k": k, "upper": {"root": idx[int(r[0][0])], "nodes": nodes}}, open(out, "w"), separators=(",", ":"))
    print(f"{out}: {len(nodes)} nodes, claim AB({p},{c}) <= {k}")


def tree2commas(tree, out):
    with open(out, "w") as f:
        for line in open(tree):
            t = line.split()
            if t and not t[0].startswith("#"):
                t[2] = commas(t[2]); line = " ".join(t) + "\n"
            f.write(line)


def cert2refuted(cert, out, use_commas):
    conv = commas if use_commas else (lambda s: s)
    res, block, kept, dropped = [], None, 0, 0
    for line in open(cert):
        t = line.split()
        if not t:
            continue
        if t[0].startswith("#"):
            res.append(line.rstrip("\n"))
        elif t[0] == "G2":
            t[1] = conv(t[1]); block = [" ".join(t)]
        elif t[0] == "END":
            t[1] = conv(t[1]); block.append(" ".join(t))
            if t[-1] == "REFUTED":
                res += block; kept += 1
            else:
                dropped += 1          # a cell the solver found solvable and then set aside; not part of the refutation
            block = None
        else:
            t[0] = conv(t[0]); block.append("  " + " ".join(t))
    open(out, "w").write("\n".join(res) + "\n")
    print(f"{out}: kept {kept} refuted blocks, dropped {dropped} other blocks")


def abproof2tree(cert, out):
    lines = [l.strip() for l in open(cert) if l.strip()]
    assert lines[0].startswith("AB_STRATEGY_CERT"), "not an ab-proof strategy certificate"
    body = [l.split() for l in lines[1:] if l[0].isdigit()]

    def code(s):
        return "".join(str(int(x) + 1) if int(x) < 9 else chr(ord("A") + int(x) - 9) for x in s.split(","))

    with open(out, "w") as f:
        f.write("# converted from an ab-proof strategy certificate; the depth column is not used by the checker\n")
        for r in body:
            f.write(" ".join([r[0], "0", code(r[1]), r[2]] + r[3:]) + "\n")
    print(f"{out}: {len(body)} nodes")


if __name__ == "__main__":
    a = sys.argv[1:]
    if not a:
        sys.exit(__doc__)
    cmd = a[0]
    if cmd == "tree2json": tree2json(int(a[1]), int(a[2]), int(a[3]), a[4], a[5])
    elif cmd == "tree2commas": tree2commas(a[1], a[2])
    elif cmd == "cert2refuted": cert2refuted(a[1], a[2], len(a) > 3 and a[3] == "commas")
    elif cmd == "abproof2tree": abproof2tree(a[1], a[2])
    else: sys.exit(__doc__)
