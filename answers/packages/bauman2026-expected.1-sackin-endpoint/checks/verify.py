#!/usr/bin/env python3
"""Exact finite identities and numerical checks for the deterministic drift."""
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from path_lengths import (binomial_mixture, drift_area, endpoint_coefficient,
                          internal_path_distributions, original_sackin_formula,
                          path_and_offshoot_means)


laws = [
    [(F(1), F(0))],
    [(F(1), F(1, 2))],
    [(F(1), F(1, 7))],
    [(F(1, 3), F(1, 3)), (F(2, 3), F(1, 5))],
    [(F(1, 2), F(0)), (F(1, 2), F(1, 3))],
]
for law in laws:
    paths, offshoots = path_and_offshoot_means(13, law)
    for m, distribution in enumerate(internal_path_distributions(13, law)):
        assert sum(distribution.values()) == 1
        assert all(0 <= length <= m * (m - 1) // 2 for length in distribution)
        expectation = sum(length * p for length, p in distribution.items())
        assert expectation == paths[m] + offshoots[m]
        assert expectation + 2 * m == original_sackin_formula(m + 1, law)
    for trials in range(10):
        values = binomial_mixture(trials, law)
        expected = sum(k * prob for k, prob in enumerate(values))
        expected_factorial_two = sum(k * (k - 1) * prob for k, prob in enumerate(values))
        assert expected == trials * sum(w * u for w, u in law)
        assert expected_factorial_two == trials * (trials - 1) * sum(w * u ** 2 for w, u in law)


for m in range(4, 14):
    examples = [
        [(F(1), F(1, m))],
        [(F(1, 2), F(1, 2 * m)), (F(1, 2), F(3, 2 * m))],
        [(1 - F(2, m), F(0)), (F(2, m), F(1, 2))],
    ]
    for idx, law in enumerate(examples):
        distribution = internal_path_distributions(m, law)[m]
        mean_u = sum(w * u for w, u in law)
        a = m * mean_u
        b = m * m * sum(w * u ** 2 for w, u in law)
        drift = drift_area(m, mean_u)
        l1_error = sum(p * abs(F(length + 2 * m, m * m) - drift)
                       for length, p in distribution.items())
        leftover = max(F(0), l1_error - (2 + a + b / 2) / m)
        assert leftover ** 2 <= 16 * (a + b) / m
        if idx == 2:
            assert a == 1 and b / m == F(1, 2)
            deficit = F(m * (m - 1), 2) - sum(
                length * p for length, p in distribution.items()
            )
            assert deficit <= F((m - 1) * (m - 2), 6)

for c in [0, .01, .5, 1., 4., 25.]:
    drift = drift_area(40_000, c / 40_000)
    assert abs(drift - endpoint_coefficient(c)) < 4e-5

print('PASS: source moment formula, rational path and offshoot laws, finite bound,')
print('      rare-split deficit bound, and six limiting drift coefficients.')
