#!/usr/bin/env python3
"""Independent verifier for an AB(p,c) strategy tree (pure Python; shares no code with the solver).
usage: python3 verify_strategy.py P C TREEFILE
Tree lines:  id depth guess nchild resp:child ...   (guess symbols 1..9, A=10, B=11, ...; resp like 0A3B)
Checks that every guess is a legal code and that, for every one of the c!/(c-p)! secrets, the walk from the
root ends with the secret itself being guessed. Prints the distribution of the number of guesses."""
import sys, itertools, collections
def sym(ch): return int(ch) if ch.isdigit() else ord(ch) - ord('A') + 10
def feedback(g, s):
    a = sum(1 for x, y in zip(g, s) if x == y)
    return f"{a}A{len(set(g) & set(s)) - a}B"
def main(p, c, path):
    nodes, root = {}, None
    for line in open(path):
        if line.startswith("#") or not line.strip(): continue
        f = line.split(); nid = int(f[0]); guess = tuple(sym(ch) for ch in f[2])
        assert len(guess) == p and len(set(guess)) == p and all(1 <= x <= c for x in guess), f"illegal guess {f[2]}"
        ch = {}
        for tok in f[4:]:
            r, k = tok.split(":"); assert r not in ch; ch[r] = int(k)
        assert len(ch) == int(f[3]) and nid not in nodes
        nodes[nid] = (guess, ch)
        if root is None: root = nid
    hist = collections.Counter()
    for s in itertools.permutations(range(1, c + 1), p):
        nid, steps = root, 0
        while True:
            guess, ch = nodes[nid]; steps += 1
            if guess == s: break
            r = feedback(guess, s); assert r in ch, f"secret {s}: no branch for {r} at node {nid}"
            nid = ch[r]; assert steps < 60
        hist[steps] += 1
    total = sum(hist.values()); tot = sum(k * v for k, v in hist.items())
    print(f"AB({p},{c}): secrets verified {total}; histogram {dict(sorted(hist.items()))}; worst case {max(hist)}; average {tot}/{total} = {tot/total:.4f}")
if __name__ == "__main__": main(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3])
