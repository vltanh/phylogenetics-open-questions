#!/usr/bin/env python3
"""Check the one-step formulas against explicit split histories and Yule formulas."""
from collections import defaultdict
from fractions import Fraction as F
from math import factorial, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from depth_moments import (b2_mean, comb_probability, mean_leaf_depth_variance,
                           mixed_sackin_b2, profile_jet, symmetric_moments, symmetric_power)


def grow(states, law):
    result = defaultdict(F)
    for leaves, probability in states.items():
        for i, (depth, mass) in enumerate(leaves):
            if mass == 0:
                continue
            for weight, x in law:
                split = ((depth+1, mass*x), (depth+1, mass*(1-x)))
                key = tuple(sorted(leaves[:i] + leaves[i+1:] + split))
                result[key] += probability * mass * weight
    return result


for power in range(21):
    for x in [F(0), F(1, 7), F(1, 2), F(1)]:
        y = x * (1 - x)
        assert sum(c * y ** j for j, c in enumerate(symmetric_power(power))) == (
            x ** power + (1 - x) ** power
        )

laws = [
    ((F(1), F(0)),),
    ((F(1), F(1, 2)),),
    ((F(1), F(1, 3)),),
    ((F(1, 3), F(0)), (F(2, 3), F(3, 5))),
    ((F(1, 2), F(1, 4)), (F(1, 2), F(4, 5))),
]
for law in laws:
    states = {((0, F(1)),): F(1)}
    for n in range(1, 8):
        moments = symmetric_moments(law, max(0, (n - 2) // 2))
        assert sum(states.values()) == 1
        means = [(sum(d for d, p in leaves),
                  sum(F(d, 2**d) for d, p in leaves),
                  sum(d*d for d, p in leaves),
                  probability)
                 for leaves, probability in states.items()]
        for first, second in [(1, 0), (0, 1), (0, 2), (2, 0), (1, 1), (3, 0), (4, 0)]:
            expected = sum(w * s**first * b**second for s, b, _, w in means)
            assert mixed_sackin_b2(n, first, second, moments) == expected
        variance = sum(w * (F(second, n) - F(s*s, n*n)) for s, _, second, w in means)
        assert mean_leaf_depth_variance(n, moments) == variance
        assert b2_mean(n, moments) == sum(w*b for _, b, _, w in means)
        weighted = sum(w * sum(p*p * F(2, 3) ** d for d, p in leaves)
                       for leaves, w in states.items())
        weighted_moments = symmetric_moments(law, n // 2)
        assert profile_jet(n, (F(2, 3),), (0,), weighted_moments, (2,))[(0,)] == weighted
        states = grow(states, law)

for n in range(1, 15):
    uniform_y = [F(factorial(j)**2, factorial(2*j + 1)) for j in range(n // 2 + 1)]
    hn = sum(F(1, k) for k in range(1, n + 1))
    assert b2_mean(n, uniform_y) == hn - F(1, n)
    assert mean_leaf_depth_variance(n, uniform_y) == 2 * (1 + F(1, n)) * hn + F(1, n) - 5

for n in range(4, 14):
    order = (n - 2) // 2
    xs = [F(i, 2 * order + 2) for i in range(order + 1)]
    ys = [x * (1 - x) for x in xs]
    weights = [1 / prod(y-z for z in ys if z != y) for y in ys]
    positive_mass = sum(w for w in weights if w > 0)
    pos = [(w / positive_mass, x) for w, x in zip(weights, xs, strict=True) if w > 0]
    neg = [(-w / positive_mass, x) for w, x in zip(weights, xs, strict=True) if w < 0]
    a = symmetric_moments(pos, order)
    b = symmetric_moments(neg, order)
    assert a[:-1] == b[:-1] and a[-1] != b[-1]
    assert comb_probability(n, a) != comb_probability(n, b)

print('PASS: weighted and unweighted profile moments, B2 and Sackin mixed moments,')
print('      Yule formulas, leaf-depth variance, and sharp symmetric moment cutoff.')
