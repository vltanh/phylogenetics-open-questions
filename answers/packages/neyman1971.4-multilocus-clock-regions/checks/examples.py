"""Exact overlap of the full two-site binary triplet laws."""

from fractions import Fraction as Q
from itertools import product
from math import prod


def solve(rows):
    """Solve an augmented system by rational elimination."""
    for col in range(len(rows)):
        pivot = next(i for i in range(col, len(rows)) if rows[i][col])
        rows[col], rows[pivot] = rows[pivot], rows[col]
        row = [v / rows[col][col] for v in rows[col]]
        rows[col] = row
        for i, r in enumerate(rows):
            if i != col:
                rows[i] = [x - r[col] * y for x, y in zip(r, row, strict=True)]
    return [r[-1] for r in rows]


def mixture(nodes, weights, word):
    def site(x, y, signs):
        s, a, b = signs
        return (1 + (s * a + s * b) * x + a * b * y) / 8
    return sum(w * prod(site(x, y, sign) for sign in word)
               for (x, y), w in zip(nodes, weights, strict=True))


def example():
    # With age 1/d and rate -d log(q), the coordinates are (q**d, q).
    left = [(q**4, q) for q in map(lambda i: Q(i, 30), (1, 4, 26))]
    right = [(q**5, q) for q in map(lambda i: Q(i, 30), (1, 2, 16, 29))]
    rows = []
    for i, j in ((0, 0), (0, 1), (1, 0), (2, 0), (1, 1), (0, 2)):
        rows.append([x**i * y**j for x, y in left] +
                    [-x**i * y**j for x, y in right] + [Q(0)])
    rows.append([Q(1)] * len(left) + [Q(0)] * len(right) + [Q(1)])
    weights = solve(rows)
    assert min(weights) > 0
    w, v = weights[:len(left)], weights[len(left):]
    assert sum(w) == sum(v) == 1
    signs = list(product((-1, 1), repeat=3))
    for length in (1, 2):
        mass = Q(0)
        for word in product(signs, repeat=length):
            p = mixture(left, w, word)
            assert p == mixture(right, v, word) and p > 0
            mass += p
        assert mass == 1
    print("Exact overlap at ages 1/4 and 1/5 for every binary triplet word of length at most 2.")


if __name__ == "__main__":
    example()
