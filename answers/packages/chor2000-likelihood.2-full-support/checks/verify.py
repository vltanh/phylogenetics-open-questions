"""Independent exact spectrum enumeration and certificate checks."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from json import dumps
from math import prod
from random import Random

from certificate import (
    BASE_COUNTS, BASE_LAW, CROSS, RADIUS, SIGNS, SPECTRUM_RADIUS, SPLITS, TILT,
    certified_ridge, detached_pair, distance, folded_moments, pair_products,
    robustness_inequalities, spectrum, tilt_function,
)


def direct_distribution(theta, split):
    totals = [F(0)] * 8
    fidelity = tuple(map(F, theta))
    flip_probability = tuple((1 - t) / 2 for t in fidelity)
    for changes in product((0, 1), repeat=5):
        likelihood = prod(p if change else 1 - p for p, change in zip(flip_probability, changes, strict=True))
        observed = [changes[j] ^ (changes[4] if j in split[1] else 0) for j in range(4)]
        folded = sum((observed[j] ^ observed[3]) << j for j in range(3))
        totals[folded] += likelihood
    return tuple(totals)


def tangent_score(data, point, moved):
    return sum(h * (y - x) / x for h, x, y in zip(data, point, moved, strict=True))


def direction_score(data, theta):
    current = spectrum(theta, SPLITS[0])
    sat = spectrum((*theta[:4], 0), SPLITS[0])
    full = spectrum((*theta[:4], 1), SPLITS[0])
    return sum(d * (hi - low) / p for d, p, low, hi in zip(data, current, sat, full, strict=True))


def check_quartet_grid(counters):
    base = detached_pair(F(1, 2), F(1, 2))
    assert tuple(p * (1 - TILT * tilt_function(z)) for p, z in zip(base, SIGNS, strict=True)) == BASE_LAW
    assert sum(BASE_LAW) == 1
    input_moments = folded_moments(BASE_LAW)
    assert input_moments == {(): 1, (0, 1): F(1, 2), (0, 2): F(-9, 32), (1, 2): F(-9, 32),
                             (0, 3): F(-9, 32), (1, 3): F(-9, 32), (2, 3): F(1, 2),
                             (0, 1, 2, 3): F(1, 4)}
    assert all(robustness_inequalities())
    params = (F(0), F(1, 3), F(1, 2), F(1))
    for split in SPLITS:
        for theta in product(params, repeat=5):
            law = spectrum(theta, split)
            assert law == direct_distribution(theta, split)
            moments = folded_moments(law)
            predicted = -TILT * sum(moments[pair] for pair in CROSS)
            assert tangent_score(BASE_LAW, base, law) == predicted <= 0
            if law == base:
                assert split == SPLITS[0] and theta[4] == 0
                assert theta[0] * theta[1] == F(1, 2) and theta[2] * theta[3] == F(1, 2)
                counters["grid_ridge_points"] += 1
            counters["model_tangent_checks"] += 1
    for i, j in product(range(1, 16), repeat=2):
        a, b = F(1, 2) + F(i, 32), F(1, 2) + F(j, 32)
        theta = (a, F(1, 2) / a, b, F(1, 2) / b, 0)
        assert direct_distribution(theta, SPLITS[0]) == base
        counters["independent_ridge_witnesses"] += 1


def check_robust_neighborhood(counters):
    random = Random(20002)
    initial = 2**54
    baseline = [int(f * initial) for f in BASE_LAW]
    component_grid = tuple(F(i, 64) for i in range(33, 64))
    for _ in range(64):
        counts = baseline.copy()
        for i in range(7):
            delta = random.randint(-32, 32)
            counts[i] += delta
            counts[-1] -= delta
        data = tuple(F(x, initial) for x in counts)
        assert distance(BASE_LAW, data) <= RADIUS
        claim = certified_ridge(counts)
        u, v = pair_products(data)
        assert claim["compatible_pendant_products"] == [str(u), str(v)]
        for sat in (F(0), F(1, 10000), F(1, 100000)):
            a, c = [random.choice(component_grid) for i in range(2)]
            points = (a, u / a, c, v / c, sat)
            actual = direct_distribution(points, SPLITS[0])
            assert sum((x - y)**2 for x, y in zip(actual, detached_pair(F(1, 2), F(1, 2)), strict=True)) < SPECTRUM_RADIUS**2
            assert direction_score(data, points) < 0
            counters["robust_gradient_checks"] += 1
        counters["nearby_count_certificates"] += 1


def check_four_leaf_inverse(counters):
    random = Random(2020002)
    for left, right in SPLITS:
        a, b = left
        c, d = right
        ordered = lambda x, y: tuple(sorted((x, y)))
        for _ in range(80):
            original = [F(random.randint(1, 12), 12) for i in range(5)]
            law = direct_distribution(original, (left, right))
            m = folded_moments(law)
            for i, j, h in ((a, b, c), (b, a, c), (c, d, a), (d, c, a)):
                assert original[i] ** 2 == m[ordered(i, j)] * m[ordered(i, h)] / m[ordered(j, h)]
            assert original[4] ** 2 == m[ordered(a, c)] * m[ordered(b, d)] / (m[ordered(a, b)] * m[ordered(c, d)])
            counters["finite_parameter_inverse_checks"] += 1


def replay():
    counters = Counter()
    check_quartet_grid(counters)
    check_robust_neighborhood(counters)
    check_four_leaf_inverse(counters)
    return {**counters, "certificate": certified_ridge(BASE_COUNTS)}


if __name__ == "__main__":
    print(dumps(replay(), indent=2))
