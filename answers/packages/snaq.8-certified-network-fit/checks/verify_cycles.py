#!/usr/bin/env python3
"""Independent exact checks of the continuous four-cycle image and profile.

No floating point maximizer is used. Closed-face candidate enumeration and a
rational grid independently check the branch-based optimizer in network_fit.py.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial

from network_fit import cycle_envelope, cycle_recover, evaluate, likelihood, universal


def triples(n):
    for a in range(n + 1):
        for b in range(n - a + 1):
            yield a, b, n - a - b


def cf(g, x, y, j):
    """Direct published mixture formula, independent of the contrast inverse."""
    k, ell = (i for i in range(3) if i != j)
    p = [F(0)] * 3
    p[j] = ((1 - g) * x + g * y) / 3
    p[k] = (1 - g) * (1 - 2 * x / 3) + g * y / 3
    p[ell] = (1 - g) * x / 3 + g * (1 - 2 * y / 3)
    return tuple(p)


def wedge(p, j):
    return min(p) >= 0 and sum(p) == 1 and all(p[j] <= x for x in p)


def face_profile(c, j):
    """Enumerate independent stationary candidates on every face of the triangle."""
    n = sum(c)
    candidates = [(F(1, 3),) * 3]
    if n:
        empirical = tuple(F(x, n) for x in c)
        if wedge(empirical, j):
            candidates.append(empirical)
        for k in range(3):
            if k == j:
                continue
            ell = next(i for i in range(3) if i not in (j, k))
            t = min(F(1, 3), F(c[j] + c[k], 2 * n))
            p = [F(0)] * 3
            p[j] = p[k] = t
            p[ell] = 1 - 2 * t
            candidates.append(tuple(p))
        k, ell = (i for i in range(3) if i != j)
        p = [F(0)] * 3
        mass = c[k] + c[ell]
        p[k] = F(c[k], mass) if mass else F(1, 2)
        p[ell] = 1 - p[k]
        candidates.append(tuple(p))
    return max(likelihood(c, p) for p in candidates)


def main():
    cases = Counter()
    checked = Counter()
    parameters = [F(1, 7), F(1, 3), F(1, 2), F(3, 4), F(9, 10)]
    for g, x, y in product(parameters, repeat=3):
        for j in range(3):
            p = cf(g, x, y, j)
            assert wedge(p, j) and p[j] > 0
            assert all(p[j] < p[i] for i in range(3) if i != j)
            recovered = cycle_recover(p, j, g)
            assert recovered == (g, x, y)
            midpoint = cycle_recover(p, j)
            assert cf(*midpoint, j) == p
            checked["parameter_roundtrips"] += 1

    grid = sorted({tuple(F(x, n) for x in c) for n in range(1, 13) for c in triples(n)})
    for p in grid:
        for j in range(3):
            if wedge(p, j):
                q = tuple((1 - F(1, 17)) * x + F(1, 17) * (F(1, 6) if i == j else F(5, 12))
                          for i, x in enumerate(p))
                assert cf(*cycle_recover(q, j), j) == q
                checked["boundary_approximations"] += 1

    for n in range(21):
        for c in triples(n):
            unrestricted = likelihood(c, tuple(F(x, n) for x in c)) if n else F(1)
            envelopes = []
            for j in range(3):
                u, p, case = cycle_envelope(c, j)
                assert wedge(p, j) and u > 0
                assert u == likelihood(c, p) == face_profile(c, j)
                cases[case] += 1
                checked["exact_face_profiles"] += 1
                envelopes.append(u)
                if n <= 7:
                    for point in grid:
                        if wedge(point, j):
                            assert likelihood(c, point) <= u
                            checked["rational_grid_dominations"] += 1
            assert max(envelopes) == unrestricted
            assert universal(c) <= unrestricted
            checked["free_order_saturation"] += 1

    nulls = [(F(1, 3),) * 3, (F(1, 10), F(2, 5), F(1, 2)),
             (F(1, 4), F(1, 4), F(1, 2))]
    nonzero = 0
    for n, p, alpha in product((8, 16, 24, 32), nulls, (F(1, 20), F(1, 5))):
        size = F(0)
        for c in triples(n):
            u, _, _ = cycle_envelope(c, 0)
            if universal(c) / u >= 1 / alpha:
                multiplicity = factorial(n) // (factorial(c[0]) * factorial(c[1]) * factorial(c[2]))
                size += multiplicity * likelihood(c, p)
        assert size <= alpha
        nonzero += size > 0
        checked["exact_size_calculations"] += 1
    assert nonzero > 0
    checked["nonzero_size_calculations"] = nonzero

    signal = {"mode": "four_cycles", "alpha": "1/20", "rows": [
        {"name": "abcd", "counts": [24, 3, 3], "nondisplayed": 0}]}
    result = evaluate(signal)
    assert result["reject"] and result["rows"][0]["pooling_case"] == "all_pool"
    duplicated = {**signal, "rows": [dict(signal["rows"][0], name="q1"),
                                     dict(signal["rows"][0], name="q2")]}
    assert evaluate(duplicated)["evidence"] == result["evidence"]
    assert set(cases) == {"empty", "empirical", "pair_pool", "all_pool"}
    print("PASS four-cycle exact checks:", dict(checked))
    print("Pooling cases:", dict(cases))


if __name__ == "__main__":
    main()
