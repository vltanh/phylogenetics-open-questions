#!/usr/bin/env python3
"""Rational checks for the quartet factors, boundary cases and score equations."""
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from quartet import (STATES, cleared_partial, equality_pattern, evaluate,
                     key_indices, packed_site, pair_path_agreement, probability_polynomial,
                     threshold_rejected)


def transition(x, a, b):
    return (1 - x) / 4 + x * (a == b)


def pruning(pattern, point):
    first, second, middle, third, fourth = point
    i, j, k, l = pattern
    right = [transition(third, b, k) * transition(fourth, b, l) for b in STATES]
    return sum(transition(first, a, i) * transition(second, a, j)
               * sum(transition(middle, a, b) * right[b] for b in STATES)
               for a in STATES) / 4


patterns = list(product(STATES, repeat=4))
representatives = {equality_pattern(pattern) for pattern in patterns}
assert len(representatives) == 15
factors = {pattern: probability_polynomial(pattern) for pattern in representatives}
points = [
    (F(0),) * 5,
    (F(1),) * 5,
    (F(1, 2), F(1, 3), F(1, 5), F(3, 7), F(7, 9)),
    (F(0), F(1), F(3, 4), F(1, 2), F(2, 3)),
]
for point in points:
    probabilities = {pattern: pruning(pattern, point) for pattern in patterns}
    assert sum(probabilities.values()) == 1
    for pattern, probability in probabilities.items():
        assert evaluate(factors[equality_pattern(pattern)], point) == probability
    agree = sum(prob for (a, b, c, d), prob in probabilities.items() if a == c)
    assert agree == pair_path_agreement([point[i] for i in (0, 2, 3)])
    if all(point):
        assert agree > F(1, 4)
assert all(pruning(pattern, points[0]) == F(1, 256) for pattern in patterns)

# Since a single-coordinate slice of each factor is affine, its derivative is
# also the difference between the independent pruning values at one and zero.
observed = sorted(representatives)
counts = [(1 << (205 + i)) + i for i in range(len(observed))]
for point in points[2:]:
    values = [pruning(pattern, point) for pattern in observed]
    if min(values) == 0:
        continue
    for i in range(5):
        left = point[:i] + (F(0),) + point[i + 1:]
        right = point[:i] + (F(1),) + point[i + 1:]
        log_slope = sum(c * (pruning(pattern, right) - pruning(pattern, left)) / value
                        for pattern, c, value in zip(observed, counts, values, strict=True))
        assert cleared_partial([factors[s] for s in observed], counts, point, i) == (
            log_slope * prod(values)
        )

constant, split = (0, 0, 0, 0), (0, 0, 1, 1)
one_edge_factors = [factors[constant], factors[split]]
huge = 1 << 214
for a, b in [(2, 1), (1, 3), (1, 5), (huge + 1, huge + 5)]:
    best = max(F(0), F(3 * a - b, 3 * (a + b)))
    for x in {F(0), F(1), best, best / 2, (1 + best) / 2}:
        point = (F(1), F(1), x, F(1), F(1))
        assert evaluate(one_edge_factors[0], point) == (1 + 3 * x) / 16
        assert evaluate(one_edge_factors[1], point) == (1 - x) / 16
        slope = cleared_partial(one_edge_factors, [a, b], point, 2)
        assert slope == F(3 * a - b, 256) - F(3 * (a + b), 256) * x
        if x < best:
            assert slope > 0
        elif x > best:
            assert slope < 0
        elif x:
            assert slope == 0
        else:
            assert slope <= 0


def dense_site(pattern, point, r):
    def entry(edge, a, b):
        x = point[edge]
        return (1 - x) / r + x * (a == b)

    i, j, k, l = pattern
    return sum(entry(0, u, i) * entry(1, u, j) * entry(2, u, v)
               * entry(3, v, k) * entry(4, v, l)
               for u in range(r) for v in range(r)) / r


def power_gates(x, count):
    z = F(1)
    for bit in bin(count)[2:]:
        z = z*z
        if bit == '1':
            z *= x
    return z


for r in (2, 3, 4, 7):
    legal = [s for s in representatives if max(s) < r]
    key = {key_indices(s) for s in product(range(r), repeat=4)}
    assert {key_indices(s) for s in legal} == key
    for point in points:
        for s in legal:
            expected = dense_site(s, point, r)
            assert 0 <= expected <= F(1, r)
            assert expected == packed_site(s, point, r)
            assert expected == packed_site(tuple(r-1-a for a in s), point, r)
    patterns_r = list(product(range(r), repeat=4))
    expected = prod(packed_site(s, points[2], r)**(i % 3) for i, s in enumerate(patterns_r))
    tally = {}
    for i, s in enumerate(patterns_r):
        k = key_indices(s)
        tally[k] = tally.get(k, 0) + i % 3
    actual = prod(power_gates(packed_site(s, points[2], r), tally[key_indices(s)]) for s in legal)
    assert expected == actual

alphabet = (1 << 2048) + 37
pattern = (alphabet - 1, 3, 3, 0)
assert packed_site(pattern, points[0], alphabet) == F(1, alphabet**4)
assert packed_site(pattern, points[1], alphabet) == 0
assert packed_site((3,)*4, points[1], alphabet) == F(1, alphabet)
assert not threshold_rejected(alphabet, 3, F(1, alphabet**3))
assert threshold_rejected(alphabet, 3, F(1, alphabet**3 - 1))
assert threshold_rejected(4, huge, F(1, 2**2048))
assert not threshold_rejected(4, huge, 0)
assert not threshold_rejected(4, 0, 1)
for r in (2, 3, 4, 23):
    for count in range(19):
        for t in (F(1, 10), F(1, r**count), F(3, r**count), F(3, 2**53)):
            assert threshold_rejected(r, count, t) == (t > F(1, r**count))

print('Verified pruning, alphabet compression, threshold rejection, score equations and quartet optima.')
