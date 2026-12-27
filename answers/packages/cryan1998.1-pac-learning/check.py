"""Exact star embeddings and finite numerical checks of the KL conversion."""

from fractions import Fraction as F
from itertools import product
from math import isclose, log, prod


def law(weights, rows):
    return {
        s: sum(
            w * prod(row[j] for row, j in zip(block, s, strict=True))
            for w, block in zip(weights, rows, strict=True)
        )
        for s in product(range(len(rows[0][0])), repeat=len(rows[0]))
    }


def extend(weights, rows, codes):
    assert len(codes) == len(set(codes)) and set(codes) <= set(range(len(weights)))
    tables = []
    for block in rows:
        edges = []
        for row in block:
            padded = [F(0)] * len(weights)
            for symbol, mass in zip(codes, row, strict=True):
                padded[symbol] = mass
            assert sum(padded) == 1
            edges.append(padded)
        tables.append(edges)
    return law(weights, tables)


def distance(p, q):
    assert set(p) == set(q)
    return sum(abs(p[s] - q[s]) for s in p)


def relative(p, q):
    assert all(not p[s] or q[s] > 0 for s in p)
    return sum(float(p[s]) * log(p[s] / q[s]) for s in p if p[s])


def check_embedding():
    weights = (F(0), F(1, 3), F(2, 3))
    d, f, b = (F(1), F(0)), (F(1, 2), F(1, 2)), (F(1, 3), F(2, 3))
    models = [[(d, f), (f, d), (b, d)], [(d, d), (f, f), (f, f)]]
    p, q = (law(weights, m) for m in models)
    assert sum(p.values()) == sum(q.values()) == 1
    for codes in [(2, 0), (0, 1), (1, 2)]:
        x, y = (extend(weights, m, codes) for m in models)
        for star, original in [(x, p), (y, q)]:
            assert sum(star.values()) == 1
            for s in star:
                if set(s) <= set(codes):
                    assert star[s] == original[tuple(codes.index(j) for j in s)]
                else:
                    assert star[s] == 0
        assert distance(x, y) == distance(p, q)
        assert isclose(relative(x, y), relative(p, q))
        assert distance(x, y) ** 2 <= 2 * relative(x, y)


def check_sharpness():
    p = {0: F(1, 2), 1: F(1, 2)}
    for c in [F(0), F(1), F(3, 2), F(199, 100)]:
        t = (2 - c) / 4
        q = {0: (1 - t) / 2, 1: (1 + t) / 2}
        assert distance(p, q) == t
        assert c < 2 * (1 - t**2)
        assert c * relative(p, q) < t**2 <= 2 * relative(p, q)


if __name__ == "__main__":
    check_embedding()
    check_sharpness()
    print("Stochastic rows, full distance and binary witnesses pass.")
