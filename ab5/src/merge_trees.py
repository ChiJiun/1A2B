#!/usr/bin/env python3
"""Merge per-class subtrees (written by `abpc class A B K ... tree`) into one AB(p,c) strategy tree.
usage: python3 merge_trees.py P C OUTFILE tree_0A2B.txt tree_0A3B.txt ...
Each input file holds the subtree for one response class of the first guess (1,2,...,p); the class is read
from the file name (..._<A>A<B>B...). Node ids are renumbered. The result is in the format of verify_strategy.py."""
import sys, re
def main(p, c, out, files):
    first = "".join(str(i) if i < 10 else chr(ord("A") + i - 10) for i in range(1, p + 1))
    lines, root_children, nxt = [], [], 1
    for path in files:
        resp = re.search(r"(\d+A\d+B)", path.split("/")[-1]).group(1)
        rows = [l.split() for l in open(path) if l.strip() and not l.startswith("#")]
        remap = {int(r[0]): nxt + i for i, r in enumerate(rows)}
        root_children.append((resp, remap[int(rows[0][0])]))
        for r in rows:
            kids = " ".join(f"{t.split(':')[0]}:{remap[int(t.split(':')[1])]}" for t in r[4:])
            lines.append(f"{remap[int(r[0])]} {r[1]} {r[2]} {r[3]}" + (" " + kids if kids else ""))
        nxt += len(rows)
    with open(out, "w") as f:
        f.write(f"# AB({p},{c}) strategy tree merged from per-class subtrees. lines: id depth guess nchild resp:child ...\n")
        f.write(f"0 1 {first} {len(root_children)} " + " ".join(f"{r}:{k}" for r, k in root_children) + "\n")
        f.write("\n".join(lines) + "\n")
    print(f"merged {len(files)} classes, {nxt} nodes -> {out}")
if __name__ == "__main__": main(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4:])
