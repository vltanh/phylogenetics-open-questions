#!/usr/bin/env python3
"""Independent exact pairwise oracle versus the linear cut-sum implementation."""
from fractions import Fraction as F
from random import Random
from continuous_edpl import evaluate, prepare


def pairwise(data):
    parent, length, uniform, atom = prepare(data)
    # Subdivide every edge at its midpoint. The original vertices have even labels.
    # A midpoint has label 2*v-1 and remains between parent[v] and v.
    par = {0: None}
    edge = {0: F(0)}
    for v in range(1, len(parent)):
        mid = 2*v-1
        par[mid] = 2*parent[v]
        par[2*v] = mid
        edge[mid] = edge[2*v] = length[v]/2
    def ancestors(v):
        ans, d = {}, F(0)
        while v is not None:
            ans[v] = d
            d += edge[v]
            v = par[v]
        return ans
    def distance(u, v):
        a, b = ancestors(u), ancestors(v)
        return min(a[k]+b[k] for k in a.keys() & b.keys())
    comp = [(2*v, atom[v], None) for v in range(len(parent)) if atom[v]]
    comp += [(2*v-1, uniform[v], v) for v in range(1, len(parent)) if uniform[v]]
    mid = F(0)
    exact = F(0)
    for p, w, u in comp:
        for q, z, v in comp:
            d = distance(p, q)
            mid += w*z*d
            exact += w*z*(length[u]/3 if u is not None and u==v else d)
    return exact, mid


def main():
    cases = 0
    # Includes a pure atom, pure uniform segment, zero lengths, branching,
    # endpoint atoms, and unequal masses on serial adjacent segments.
    rng = Random(2010)
    for n in range(1, 18):
        for _ in range(30):
            parent = [None]+[rng.randrange(v) for v in range(1,n)]
            length = [0]+[F(rng.randrange(8), rng.randrange(1,8)) for _ in range(1,n)]
            raw = [rng.randrange(8) for _ in range(2*n-1)]
            if not sum(raw): raw[0] = 1
            z = sum(raw)
            atom = [F(x,z) for x in raw[:n]]
            uniform = [0]+[F(x,z) for x in raw[n:]]
            data = {'parent': parent,'length':length,'uniform_mass':uniform,'atom_mass':atom}
            got = evaluate(data)
            expected, mid = pairwise(data)
            assert got['expected_distance']==expected, data
            assert got['midpoint_expected_distance']==mid, data
            assert 0<=expected-mid<=max(length)/3, data
            cases += 1
    pure = {'parent':[None,0], 'length':[0,6], 'uniform_mass':[0,1], 'atom_mass':[0,0]}
    got = evaluate(pure)
    assert got['expected_distance']==2 and got['midpoint_expected_distance']==0
    assert got['normalized_edpl']==F(1,3)
    print(f'{cases} exact rational tree comparisons passed; sharp single-edge case passed.')


if __name__ == '__main__': main()
