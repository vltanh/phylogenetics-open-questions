#!/usr/bin/env python3
"""Independent exact labelled-MSC audit, using no calibration formula in the solver.

Every lineage is a literal rooted binary subtree.  A finite population edge is
evaluated by integrating the pure-death forward equations as rational linear
combinations of exp(-binom(k,2)*t).  Input x is exp(-t), supplied as a Fraction.
This is a small-case check, not the proof of the arbitrary-taxon bound.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations


def leaves(tree):
    return frozenset([tree]) if isinstance(tree, int) else leaves(tree[0]) | leaves(tree[1])


def clades(tree):
    return [] if isinstance(tree, int) else [leaves(tree)] + clades(tree[0]) + clades(tree[1])


def canonical(tree):
    return tree if isinstance(tree, int) else tuple(sorted(map(canonical, tree), key=repr))


def forest(trees):
    return tuple(sorted(trees, key=repr))


def merge(trees, i, j):
    return forest([t for k, t in enumerate(trees) if k not in (i, j)]
                  + [canonical((trees[i], trees[j]))])


@lru_cache(None)
def edge(trees, x):
    k = len(trees)
    if k <= 1:
        return ((trees, F(1)),)
    layer = {trees: {k * (k - 1) // 2: F(1)}}
    out = {}
    for ell in range(k, 0, -1):
        for ff, coeffs in layer.items():
            mass = sum(c * x ** rate for rate, c in coeffs.items())
            assert mass >= 0
            if mass:
                out[ff] = mass
        below = {}
        next_rate = (ell - 1) * (ell - 2) // 2
        for ff, coeffs in layer.items():
            for i, j in combinations(range(ell), 2):
                target = below.setdefault(merge(ff, i, j), defaultdict(F))
                for rate, coefficient in coeffs.items():
                    quotient = coefficient / F(next_rate - rate)
                    target[rate] += quotient
                    target[next_rate] -= quotient
        layer = below
    assert sum(out.values()) == 1
    return tuple(out.items())


@lru_cache(None)
def root(trees):
    if len(trees) == 1:
        return ((trees[0], F(1)),)
    out = defaultdict(F)
    k = len(trees)
    for i, j in combinations(range(k), 2):
        for tree, p in root(merge(trees, i, j)):
            out[tree] += p / F(k * (k - 1) // 2)
    assert sum(out.values()) == 1
    return tuple(out.items())


def gene_law(species, survival):
    def visit(node):
        if isinstance(node, int):
            return {(node,): F(1)}
        out = defaultdict(F)
        for left, pleft in visit(node[0]).items():
            for right, pright in visit(node[1]).items():
                for ff, p in edge(forest(left + right), survival[leaves(node)]):
                    out[ff] += pleft * pright * p
        return out
    out = defaultdict(F)
    for left, pleft in visit(species[0]).items():
        for right, pright in visit(species[1]).items():
            for tree, p in root(forest(left + right)):
                out[tree] += pleft * pright * p
    assert sum(out.values()) == 1
    return out


def main():
    species = [
        ((0, 1), 2), (((0, 1), 2), 3), ((0, 1), (2, 3)),
        ((((0, 1), 2), 3), 4), (((0, 1), (2, 3)), 4),
        (((0, 1), 2), (3, 4)), (((((0, 1), 2), 3), 4), 5),
        ((((0, 1), 2), (3, 4)), 5), ((((0, 1), 2), 3), (4, 5)),
        (((0, 1), (2, 3)), (4, 5)),
    ]
    checks = 0
    for sp in species:
        n = len(leaves(sp))
        cs = [c for c in clades(sp) if len(c) < n]
        vectors = [tuple(F(1, 2) for _ in cs),
                   tuple(F(i + 1, i + 3) for i, _ in enumerate(cs)),
                   tuple(F(1, 10) if i % 2 else F(9, 10) for i, _ in enumerate(cs))]
        for values in vectors:
            xs = dict(zip(cs, values))
            dist = gene_law(sp, xs)
            for cherry in [c for c in cs if len(c) == 2]:
                mu = sum((p for g, p in dist.items() if cherry not in clades(g)), F(0))
                q = mu / xs[cherry]
                assert F(2, 3) <= q <= 1 - F(2, 3 * (n - 1))
                checks += 1
    pair = frozenset([0, 1])
    for x, y in [(F(3, 4), F(1, 2)), (F(13, 18), F(3, 4))]:
        law = gene_law(((0, 1), (2, 3)), {pair: x, frozenset([2, 3]): y})
        mu = sum((p for g, p in law.items() if pair not in clades(g)), F(0))
        assert mu == F(13, 24)
    print(f"Passed {checks} exact literal-MSC cherry envelopes on 10 shapes and 30 parameter vectors;")
    print("both positive balanced-quartet collision laws also give exactly 13/24.")


if __name__ == "__main__":
    main()
