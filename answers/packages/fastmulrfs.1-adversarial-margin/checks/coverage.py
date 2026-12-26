#!/usr/bin/env python3
"""Exact marked-clade and species-filter checks by backward pair mergers."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations
import json
from math import comb

from verify import graph_splits, project


@cache
def assignments(k, d):
    """Surjective mark assignments via the last tip's label."""
    if not k or not d:
        return int(k == d)
    return d * (assignments(k - 1, d) + assignments(k - 1, d - 1))


@cache
def clade(a, b):
    """A cross-group merger before the target coalesces prevents its clade."""
    if a == 1:
        return F(1)
    mass = comb(a, 2) * clade(a - 1, b)
    if b > 1:
        mass += comb(b, 2) * clade(a, b - 1)
    return mass / comb(a + b, 2)


@cache
def joint(m, n, d):
    """Mass at a specified n-species set of a particular d-species clade."""
    total = F(0)
    for k in range(1, m):
        placements = comb(m, k)
        p = clade(k, m - k)
        assert p * placements == F(2 * m, k * (k + 1))
        total += placements * p * assignments(k, d) * assignments(m - k, n - d)
    return total / 6**m


def check_marks():
    truth = graph_splits((6, (0, (1, (2, (3, (4, 5)))))))
    rival = graph_splits((6, (0, (1, ((2, 3), (4, 5))))))
    groups = []
    for n in range(7):
        for subset in combinations(range(6), n):
            labels = frozenset((*subset, 6))
            sides = []
            for splits in (truth, rival):
                restricted = project(splits, labels)
                sides.append([len(side) for cut in restricted for side in cut if 6 not in side])
            groups.append((n, *sides))
    for m in range(1, 49):
        moments = [F(0)] * 7
        worst = visible = F(0)
        for n, a, b in groups:
            difference = sum(joint(m, n, d) for d in b) - sum(joint(m, n, d) for d in a)
            moments[n] += difference
            # An arbitrary filter may discard any positive incomplete class.
            if n == 6 or difference < 0:
                worst += difference
            visible += sum(comb(n, d) * joint(m, n, d) for d in range(2, n))
        assert visible <= 128 * m * F(5, 6)**m
        assert worst >= (F(5, 3888) if m == 6 else 0)
        assert moments[:4] == [0] * 4
        for n, multiplicity in ((4, 1), (5, 2), (6, 1)):
            assert moments[n] == multiplicity * (joint(m, n, 2) - joint(m, n, 3))
        if m == 6:
            assert worst == F(5, 3888)


def check_rates(c):
    a, s = F(1, c**4), F(1, c**3)
    u = 6 * s * (1 - s)**5
    t = u / (a + (1 - a) * u)
    r = (1 - a) * t
    pgf = lambda z: a * z / (1 - (1 - a) * z)
    assert pgf(1 - u) + t == 1
    short = F(22, c**6)
    error = 1 - pgf((1 - s)**6 + u) + short
    acceptance = 1 - 6 * (pgf(1 - s) + short)
    assert error <= F(16, c**2)
    assert acceptance >= 1 - F(7, c)
    w6 = t * (1 - r) * r**5
    assert w6 * F(5, 3888) - 2 * error >= F(1, 20000 * c)
    assert (F(3840, c) + error) / acceptance <= F(4000, c)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run Python with assertions enabled')
    check_marks()
    for parameter in (10**6, 10**7, 10**12):
        check_rates(parameter)
    print(json.dumps({'status': 'pass', 'method': 'exact backward pair-merger probabilities'}))
