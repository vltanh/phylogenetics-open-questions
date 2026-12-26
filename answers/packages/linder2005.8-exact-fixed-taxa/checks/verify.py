#!/usr/bin/env python3
"""Rational checks for the quartet factors, boundary cases and score equations."""
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from quartet import (STATES, cleared_partial, equality_pattern, evaluate,
                     pair_path_agreement, probability_polynomial)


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

print('PASS: 15 JC quartet pattern orbits, exact pruning and score equations,')
print('      saturation and 215-bit compressed-count boundary and interior optima.')
