"""Replay exact shell maxima, topology refinements, and pair posteriors."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import prod
from distance_prior import balanced_pair_bound, incident_triads, posterior_pair

def graph_maxima():
    vertices = range(5)
    edges = list(combinations(vertices, 2))
    for mask in range(1 << len(edges)):
        relation = {edge for i, edge in enumerate(edges) if mask >> i & 1}
        clique = max(k for k in range(1, 6)
                     if any(set(combinations(C, 2)) <= relation
                            for C in combinations(vertices, k)))
        for g in range(2, 8):
            optimum = max(
                sum(tuple(sorted(pair)) in relation for pair in combinations(z, 2))
                for z in combinations_with_replacement(vertices, g))
            assert Q(optimum, g*(g-1)//2) == balanced_pair_bound(g, clique)

def topologies(n):
    full = (1 << n) - 1
    splits = [s for s in range(2, full, 2) if 2 <= s.bit_count() <= n - 2]
    def compatible(a, b):
        return (a & b) in (0, a, b)
    return [frozenset(S) for S in combinations(splits, n-3)
            if all(compatible(a, b) for a, b in combinations(S, 2))]

def split_triads(trees):
    cores = {tree - {s} for tree in trees for s in tree}
    return {core: {t for t in trees if core <= t} for core in cores}

def apply_likelihoods(trees, triads, rows, rho, first, second):
    mix = 3*rho/2
    dist = Counter()
    for z in product(trees, repeat=len(rows)):
        in_triads = sum(set(z) <= t for t in triads.values())
        prior = mix*Q(in_triads, len(triads)*3**len(rows))
        if len(set(z)) == 1:
            prior += (1-mix)/len(trees)
        d = len(z[first]-z[second])
        mass = prior * prod(row.get(t, 0) for row, t in zip(rows, z, strict=True))
        dist[d] += mass
    evidence = sum(dist.values())
    if not evidence:
        try:
            posterior_pair(rows, 5, rho, first, second)
        except ValueError:
            return
        raise AssertionError("zero evidence accepted")
    assert posterior_pair(rows, 5, rho, first, second) == (evidence, dist[1]/evidence)
    assert all(not mass for d, mass in dist.items() if d > 1)

def ordered_gibbs():
    # All three four-tip trees have the same unlabelled shape.
    x = Q(1, 2)
    weight = {(a,b,c): x**((a != b) + (b != c))
              for a,b,c in product(range(3), repeat=3)}
    Z = sum(weight.values())
    assert Z == 3*(1+2*x)**2 == 12
    assert sum(w for (a,b,c), w in weight.items() if a != b)/Z == Q(1, 2)
    assert sum(w for (a,b,c), w in weight.items() if a != c)/Z == Q(5, 8)

def main():
    for n in range(4, 8):
        trees = topologies(n)
        triads = split_triads(trees)
        assert all(len(triad) == 3 for triad in triads.values())
        for tree in trees:
            inc = dict(incident_triads(tree, n))
            assert {core: set(triad) for core, triad in inc.items()} == {
                core: triad for core, triad in triads.items() if tree in triad}
            independent = {t for t in trees if len(tree-t) == 1}
            assert independent == set.union(*(set(C) for C in inc.values())) - {tree}
    trees = topologies(5)
    triads = split_triads(trees)
    a = trees[0]
    b, c = next(v - {a} for v in triads.values() if a in v)
    d = next(t for t in trees if len(a-t) == 2)
    for rows in (({a:2,b:Q(2,3)}, {a:Q(4,5),b:1,c:Q(1,9)}, {a:3,c:Q(1,7)}),
                 ({a:1}, {d:2}), ({a:1}, {b:2}), ({a:1}, {}), ({a:1}, {a:1})):
        for rho in (Q(0), Q(1,4), Q(2,3)):
            for i,j in combinations(range(len(rows)), 2):
                apply_likelihoods(trees, triads, rows, rho, i, j)
    ordered_gibbs()
    graph_maxima()
    print("Compatible-split topology enumeration, exact sparse posteriors, path Gibbs normalization and all five-vertex shell maxima passed.")

if __name__ == "__main__":
    main()
