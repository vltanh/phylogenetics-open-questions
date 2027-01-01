"""Exact laws by edge cuts and an exhaustive small-grid check of the tied-cherry reduction."""

from fractions import Fraction as F
from itertools import product
from math import prod


def sites(pi, edges, leaves, mass, shape):
    """Compute every cell by conditioning on which edges copy the parent state."""
    law = {x: F(0) for x in product(range(len(pi)), repeat=leaves)}
    nodes = 1 + max(max(x, y) for x, y, _ in edges)
    for bits in product((False, True), repeat=len(edges)):
        stay = sum(t for (_, _, t), keep in zip(edges, bits) if keep)
        cut = [t for (_, _, t), keep in zip(edges, bits) if not keep]
        # Expand the product of the reset probabilities before averaging over rates.
        probability = F(0)
        for subset in product((False, True), repeat=len(cut)):
            length = stay + sum(t for t, pick in zip(cut, subset) if pick)
            probability += (-1)**sum(subset) * (mass + (1 - mass) / F(1 + length)**shape)
        assert probability >= 0
        components = list(range(nodes))
        for (u, v, _), keep in zip(edges, bits):
            if keep:
                components = [components[u] if c == components[v] else c for c in components]
        for x in law:
            coloring = dict(zip(components, x))
            if all(coloring[g] == i for g, i in zip(components, x)):
                law[x] += probability * prod(pi[j] for j in coloring.values())
    assert sum(law.values()) == 1 and min(law.values()) >= 0
    return law


def tripod(pi, mass, shape, x):
    return sites(pi, [(i, 3, x) for i in range(3)], 3, mass, shape)


def quartet(mass, shape, x):
    return sites([F(1, 2)] * 2, [(i, 4+i//2, x/2) for i in range(4)] +
                 [(4, 5, x)], 4, mass, shape)


def geometry():
    seen = set()
    for a, b, c, d, e in product(range(6), repeat=5):
        if a > b or c > d or not e:
            continue
        distances = {a+b, c+d, a+c+e, a+d+e, b+c+e, b+d+e}
        if 0 in distances or len(distances) != 2:
            continue
        s, long = sorted(distances)
        def bound(i, j, u, v):
            return u == v and 2*v == s and v <= j <= e+v and j+e+v == long
        assert bound(a, b, c, d) or bound(c, d, a, b)
        seen.add((a == b, c == d))
    assert seen == {(True, True), (False, True), (True, False)}


if __name__ == "__main__":
    for k in (3, 4, 5):
        pi = [F(2*i, k*(k+1)) for i in range(1, k+1)]
        assert tripod(pi, F(31, 76), 1, F(19, 7)) == tripod(pi, F(7, 16), 2, F(1))
    binary = quartet(F(3, 11), 1, F(11, 5))
    assert binary == quartet(F(1, 3), 2, F(1))
    for x, prob in binary.items():
        a, b, c, d = (1-2*i for i in x)
        assert prob == (1 + F(a*b+c*d, 2) + F(11, 27)*((a+b)*(c+d)+a*b*c*d))/16
    geometry()
    print("Exact tripod and quartet cells and tied-cherry inequalities passed.")
