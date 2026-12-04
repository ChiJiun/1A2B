#!/usr/bin/env python3
"""Independent verifier for an AB(5,9) strategy tree (pure Python, no shared code with the solver).
usage: python3 verify_strategy.py TREEFILE
Tree file lines:  id depth guess nchild resp:child ...   (resp like 0A3B)
Checks: every guess is a legal code; for every one of the 15120 secrets the walk from the root
ends with the secret being guessed; reports the number of guesses per secret."""
import sys, itertools, collections

def feedback(g, s):
    a = sum(1 for x, y in zip(g, s) if x == y)
    b = len(set(g) & set(s)) - a
    return f"{a}A{b}B"

def main(path):
    nodes = {}
    root = None
    for line in open(path):
        if line.startswith("#") or not line.strip():
            continue
        f = line.split()
        nid, guess, nch = int(f[0]), tuple(int(c) for c in f[2]), int(f[3])
        assert len(guess) == 5 and len(set(guess)) == 5 and all(1 <= c <= 9 for c in guess), f"illegal guess {f[2]}"
        ch = {}
        for tok in f[4:]:
            r, c = tok.split(":")
            assert r not in ch
            ch[r] = int(c)
        assert len(ch) == nch
        assert nid not in nodes
        nodes[nid] = (guess, ch)
        if root is None:
            root = nid
    hist = collections.Counter()
    for s in itertools.permutations(range(1, 10), 5):
        nid, steps = root, 0
        while True:
            guess, ch = nodes[nid]
            steps += 1
            if guess == s:
                break
            r = feedback(guess, s)
            assert r in ch, f"secret {s}: no branch for {r} at node {nid}"
            nid = ch[r]
            assert steps < 50
        hist[steps] += 1
    total = sum(hist.values())
    assert total == 15120
    print("secrets verified:", total)
    print("guesses histogram:", dict(sorted(hist.items())))
    print("worst case:", max(hist), " average:", sum(k * v for k, v in hist.items()), "/", total, "=", round(sum(k * v for k, v in hist.items()) / total, 4))
    return max(hist)

if __name__ == "__main__":
    main(sys.argv[1])
