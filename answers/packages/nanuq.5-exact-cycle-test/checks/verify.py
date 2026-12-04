"""Exact tests of the truncated-segment LRT, calibration, and model geometry."""

from fractions import Fraction as F
from itertools import permutations, product
from math import comb
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cycle_test import FixedSize, evaluate, simplex_distance, subdivide, supremum


def count_triples(n):
    return [(i, j, n - i - j) for i in range(n + 1) for j in range(n - i + 1)]


def branch(axis, x):
    return tuple(x if j == axis else (1 - x) / 2 for j in range(3))


def likelihood(q, y):
    return q[0] ** y[0] * q[1] ** y[1] * q[2] ** y[2]


def direct_ratio(y, floor):
    n = sum(y)
    freqs = tuple(F(m, n) for m in y)
    best = max(likelihood(branch(i, max(floor, freqs[i])), y) for i in range(3))
    return best / likelihood(freqs, y)


def count_mass(y, q):
    return comb(sum(y), y[0]) * comb(y[1] + y[2], y[1]) * likelihood(q, y)


def check_coefficients():
    checked = 0
    for n, floor in product(range(1, 14), (F(0), F(1, 6), F(1, 3), F(2, 5))):
        test = FixedSize(n, floor)
        ratios = {y: direct_ratio(y, floor) for y in count_triples(n)}
        assert all(F(*test.fraction(y)) == observed for y, observed in ratios.items())
        for y, score in ratios.items():
            realized = test.coefficients(y)
            expected = tuple(
                sum(comb(n - k, j) for j in range(n - k + 1) if ratios[k, j, n - k - j] <= score)
                / F(2 ** (n - k))
                for k in range(n + 1)
            )
            assert realized == expected
            checked += 1
            if tuple(sorted(y)) != y:
                continue
            for axis, x in product(range(3), (floor, (1 + floor) / 2, F(1))):
                q = branch(axis, x)
                brute = sum(count_mass(v, q) for v, r in ratios.items() if r <= score)
                assert evaluate(realized, x) == brute
    return checked


def check_subdivision():
    rng = random.Random(3125)
    for n in range(1, 15):
        inputs = tuple(F(rng.randrange(17), 16) for _ in range(n + 1))
        for cut in (F(1, 6), F(1, 2), F(9, 11)):
            left, right = subdivide(inputs, cut)
            # Validate by direct Bernstein evaluation on both child ranges.
            assert left[-1] == right[0] == evaluate(inputs, cut)
            for parameter in (F(0), F(1, 4), F(1, 2), F(2, 3), F(1)):
                assert evaluate(left, parameter) == evaluate(inputs, cut * parameter)
                assert evaluate(right, parameter) == evaluate(inputs, cut + (1 - cut) * parameter)
            earlier = supremum(inputs, cut, F(1, 1000), 3)
            later = supremum(inputs, cut, F(1, 1000), 1000)
            assert earlier.lower <= later.lower <= later.upper <= earlier.upper
            assert later.upper - later.lower <= F(1, 1000)
            for step in range(65):
                assert evaluate(inputs, cut + (1 - cut) * F(step, 64)) <= later.upper


def check_size():
    total = 0
    alpha = F(1, 20)
    for n, floor in product(range(1, 10), (F(0), F(1, 6), F(1, 3))):
        model = FixedSize(n, floor)
        critical = [y for y in count_triples(n) if model.calibrate(y, alpha=alpha, budget=20).upper <= alpha]
        for x in [floor + (1 - floor) * F(i, 32) for i in range(33)]:
            q = branch(0, x)
            assert sum(count_mass(y, q) for y in critical) <= alpha
            total += 1
    return total


def check_examples():
    data = (10, 9, 1)
    model = FixedSize(sum(data))
    coefficients = model.coefficients(data)
    witness = evaluate(coefficients, F(7, 8))
    assert witness > max(evaluate(coefficients, x) for x in (F(1, 6), F(1, 3), F(1)))
    bracket = model.calibrate(data)
    assert F(21971, 100000) < bracket.lower <= bracket.upper < F(21973, 100000)
    data = (40, 40, 0)
    boundary = FixedSize(sum(data)).calibrate(data, tolerance=F(1, 10**10))
    assert F(487, 10**9) < boundary.lower == boundary.upper < F(489, 10**9)
    assert FixedSize(sum(data), F(0)).calibrate(data).lower == 1

    for p0 in [F(1, 6) + F(i, 180) for i in range(1, 150)]:
        h = 3 * (1 - p0) / 2
        delta = min(F(1, 2), (F(5, 4) - h) / 2)
        x2 = x4 = 1 - delta
        x3 = delta
        a = (x2 + 3 - x3 + x4) / 4
        x1 = h / a
        assert all(0 < x < 1 for x in (x1, x2, x3, x4))
        distinct = 1 - F(2, 3) * x1 * a
        assert distinct == p0
        if p0 >= F(1, 3):
            continue
        for q0, q1, q2 in permutations(branch(0, p0)):
            if not q2 < min(q0, q1):
                continue
            gamma = (1 + q1 - q0) / 2
            u = 3 * q2 / (1 + q0 - q1)
            v = 3 * q2 / (1 + q1 - q0)
            assert all(0 < x < 1 for x in (gamma, u, v))
            z = ((1 - gamma) * u + gamma * v) / 3
            assert (z + (1 - gamma) * (1 - u), z + gamma * (1 - v), z) == (q0, q1, q2)

    grid = [F(i, 60) for i in range(10, 61)]
    for raw in count_triples(18):
        p = tuple(F(x, 18) for x in raw)
        # The nearest point clamps the distinguished coordinate.
        witness = min(
            sum(abs(x - y) for x, y in zip(p, branch(i, max(p[i], F(1, 6))), strict=True))
            for i in range(3)
        )
        assert simplex_distance(p) == witness
        assert all(
            witness <= sum(abs(y - z) for y, z in zip(p, branch(i, x), strict=True))
            for i, x in product(range(3), grid)
        )


if __name__ == "__main__":
    n = check_coefficients()
    check_subdivision()
    num_null = check_size()
    check_examples()
    print(f"Verified {n} accelerated coefficient vectors and {num_null} finite null-grid size checks.")
    print("Rational subdivision, interior maximizer, truncated-null separation, and geometry checks passed.")
