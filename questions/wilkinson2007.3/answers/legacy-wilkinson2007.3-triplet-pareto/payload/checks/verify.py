#!/usr/bin/env python3
"""Independent, exact verification of the three-input triplet-fit witness.

Only Python's standard library is used. This is a cross-check; the universal
upper bound is proved independently in Lean by a root-split certificate.
"""
from functools import lru_cache
from itertools import combinations

A = ((((0, 5), 4), (1, 3)), 2)
B = ((((0, 5), 1), (2, 4)), 3)
C = ((0, (1, 3)), ((2, 4), 5))
W = (((0, 5), (2, 4)), (1, 3))
PROFILE = (A, B, C)
BOUNDS = (0,0,0,0,0,0,0,3,0,0,0,2,0,2,2,9,
          0,0,0,2,0,2,2,9,0,2,2,7,2,7,8,20,
          0,0,0,2,0,2,2,9,0,2,2,8,2,7,7,20,
          0,2,2,7,2,8,7,20,3,9,9,20,9,20,20,36)

def clusters(t):
    if isinstance(t, int):
        return frozenset((t,)), []
    a, ca = clusters(t[0]); b, cb = clusters(t[1])
    assert a.isdisjoint(b)
    return a | b, ca + cb + [a | b]

def displayed(t):
    leaves, cs = clusters(t)
    return frozenset((a, b, c) for a, b in combinations(sorted(leaves), 2)
                     for c in leaves - {a, b}
                     if any(a in x and b in x and c not in x for x in cs))

@lru_cache(None)
def all_trees(mask):
    if mask & (mask - 1) == 0:
        return (mask.bit_length() - 1,)
    out = []; first = mask & -mask; sub = (mask - 1) & mask
    while sub:
        other = mask ^ sub
        if other and sub & first:
            out.extend((a, b) for a in all_trees(sub) for b in all_trees(other))
        sub = (sub - 1) & mask
    return tuple(out)

def main():
    ds = tuple(map(displayed, PROFILE)); dw = displayed(W)
    assert all(clusters(t)[0] == frozenset(range(6)) for t in PROFILE + (W,))
    assert all(len(x) == 20 for x in ds + (dw,))
    assert all((0, 1, 2) in x for x in ds)
    assert (0, 1, 2) not in dw and (0, 2, 1) in dw
    weights = {q: sum(q in x for x in ds) for q in set.union(*(set(x) for x in ds))}
    def cross(a, b):
        return sum(w for (x,y,z),w in weights.items()
                   if ((a >> x & 1 and a >> y & 1 and b >> z & 1) or
                       (b >> x & 1 and b >> y & 1 and a >> z & 1)))
    cases = 0
    for a in range(64):
        for b in range(64):
            if not a & b:
                assert BOUNDS[a] + BOUNDS[b] + cross(a,b) <= BOUNDS[a | b]
                cases += 1
    trees = all_trees(63)
    assert len(trees) == 945
    scores = [sum(len(displayed(t) & x) for x in ds) for t in trees]
    assert max(scores) == sum(len(dw & x) for x in ds) == 36
    assert scores.count(36) == 5
    print(f"PASS: {cases} disjoint-mask inequalities; {len(trees)} rooted binary trees")
    print("PASS: three equal inputs, optimum 36, five optimal topologies, unanimous 01|2 contradicted")

if __name__ == '__main__':
    main()
