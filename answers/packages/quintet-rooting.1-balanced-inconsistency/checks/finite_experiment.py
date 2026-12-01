#!/usr/bin/env python3
"""Independent exact checks of the finite, non-Gaussian QR argument.

This supplements the proof draft; finite checks do not replace its all-sample
statements.  The seven-category enumeration pools the nine coordinates not
used by the comparison cone and retains their exact total probability.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial
import json


def cone(u, v, a, b, c, d):
    return abs(a - b) + abs(c - d) < 2 * abs(u - v + a + b - c - d)


def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for first in range(n + 1):
            for rest in compositions(n - first, k - 1):
                yield (first,) + rest


def verify():
    covered = 0
    for a, b, c, d in product(range(5), repeat=4):
        for x in range(-4, 5):
            assignments = [(a, b, c, d), (a, c, b, d), (a, d, c, b),
                           (c, d, a, b), (d, b, c, a), (c, b, a, d)]
            if a != b:
                assert any(cone(x, 0, *v) for v in assignments)
            covered += 1
    last_draw = 0
    for a, b in product(range(-3, 4), repeat=2):
        for q in (F(1, 100), F(1, 15), F(1, 3)):
            unequal = q * (a + 1 != b) + q * (a != b + 1) + (1 - 2 * q) * (a != b)
            assert unequal >= 2 * q
            last_draw += 1
    experiments = states = 0
    for X, Y, Z in ((F(1, 2), F(1, 2), F(1, 2)),
                    (F(1, 3), F(2, 3), F(3, 4)),
                    (F(3, 4), F(1, 4), F(2, 3))):
        q = X * Y * Z * (5 - 3 * Y**2) / 30
        p = q + Y * Z * (1 - X) / 3
        law = (p, p, q, q, q, q, 1 - 2 * p - 4 * q)
        assert all(x > 0 for x in law) and sum(law) == 1
        for n in range(1, 7):
            total = bad = unequal = squared = F(0)
            for counts in compositions(n, len(law)):
                mass = F(factorial(n))
                for k, value in zip(counts, law):
                    mass *= value**k / factorial(k)
                total += mass
                bad += mass * cone(*counts[:6])
                unequal += mass * (counts[2] != counts[3])
                squared += mass * sum((k - n * value)**2 for k, value in zip(counts, law))
                states += 1
            assert total == 1
            assert unequal >= 2 * q
            assert unequal <= 6 * bad
            assert bad >= q / 3
            assert squared == n * (1 - sum(value**2 for value in law))
            experiments += 1
    return dict(six_cone_vectors=covered, last_draw_cases=last_draw,
                exact_multinomial_experiments=experiments, exact_count_vectors=states,
                simulation_used=False)


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2, sort_keys=True))
