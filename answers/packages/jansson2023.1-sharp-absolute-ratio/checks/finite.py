"""Exact finite q-MAXRTC absolute guarantee and deterministic assignment of weighted labels.

Input JSON on stdin: {"n": 5, "q": 3, "triplets": [[0,1,2,"3/2"], ...]}.
Children arrays encode internal vertices; integers in the output denote taxon leaves.
"""
from fractions import Fraction
from itertools import combinations, permutations
from math import comb
import json
import sys


def full_profile(n, q):
    if (n, q) == (1, 0):
        return 0, 0
    if not 1 <= q < n:
        raise ValueError("require 1 <= q < n, or the single-leaf state (1, 0)")
    values = {(1, 0): 0}
    histories = {}
    for total in range(2, n+1):
        limit = min(q, total-1)-1
        g = {(0, 0): 0}
        parents = {}
        items = [(a, b, v+comb(a,2)*(total-a)) for (a,b),v in values.items() if b <= limit]
        for used in range(1,total+1):
            for nodes in range(limit+1):
                for a,b,gain in items:
                    key = (used-a,nodes-b)
                    if key not in g:
                        continue
                    score = g[key]+gain
                    if score > g.get((used,nodes),-1):
                        g[used,nodes] = score
                        parents[used,nodes] = (a,b)
        histories[total] = parents
        for budget in range(limit+1):
            if (total,budget) in g:
                values[total,budget+1] = g[total,budget]
    position = iter(range(n))
    def recover(a,b):
        if b == 0:
            assert a == 1
            return next(position)
        choices = histories[a]
        leaves, nodes, kids = a, b-1, []
        while leaves:
            da,db = choices[leaves,nodes]
            kids.append(recover(da,db))
            leaves -= da
            nodes -= db
        assert nodes == 0 and len(kids) >= 2
        return kids
    return values[n,q], recover(n,q)


def addresses(tree, prefix=()):
    if isinstance(tree,int):
        return {tree: prefix}
    d = {}
    for i,child in enumerate(tree):
        d.update(addresses(child,prefix+(i,)))
    return d


def resolve(pa,pb,pc):
    for a,b,c in zip(pa,pb,pc):
        if a == b != c:
            return True
        if a != b or b != c:
            return False
    return False


def fit(n,q,rows):
    if n < 3:
        raise ValueError("the triplet fraction requires at least three taxa")
    optimum,tree = full_profile(n,q)
    obs = [(a,b,c,Fraction(w)) for a,b,c,w in rows]
    if any(w<0 or len({a,b,c})!=3 or min(a,b,c)<0 or max(a,b,c)>=n for a,b,c,w in obs):
        raise ValueError("triplets need distinct in-range taxa and nonnegative rational weights")
    paths = addresses(tree)
    display = {(a,b,c) for a,b,c in permutations(range(n),3)
               if resolve(paths[a],paths[b],paths[c])}
    assignment = {}
    unused = set(range(n))
    def expectation():
        score = 0
        for a,b,c,w in obs:
            t = (a,b,c)
            missing = [x for x in t if x not in assignment]
            placements = successes = 0
            for positions in permutations(unused,len(missing)):
                trial = assignment | dict(zip(missing,positions))
                successes += tuple(trial[x] for x in t) in display
                placements += 1
            score += w*Fraction(successes,placements)
        return score
    score = expectation()
    W = sum(w for _,_,_,w in obs)
    assert score == Fraction(optimum,3*comb(n,3))*W
    for taxon in range(n):
        candidates = []
        for pos in sorted(unused):
            assignment[taxon] = pos
            unused.remove(pos)
            candidates.append((expectation(),pos))
            unused.add(pos)
        new,pos = max(candidates)
        assert new >= score
        assignment[taxon] = pos
        unused.remove(pos)
        score = new
    inverse = {p:a for a,p in assignment.items()}
    def label(t):
        return inverse[t] if isinstance(t,int) else [label(c) for c in t]
    return {"tree":label(tree),"score":str(score),
            "sharp_finite_fraction":str(Fraction(optimum,3*comb(n,3)))}


if __name__ == "__main__":
    data = json.load(sys.stdin)
    print(json.dumps(fit(data["n"],data["q"],data["triplets"])))
