"""Exact path probabilities and calibration of the hybridization test."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from selection import fitted, predictive, select, tree_supremum, tree_test
from verify import msc_joint


def increment(row, x):
    return tuple(c + (i == x) for i, c in enumerate(row))


def alarm_probability(p, law, n, alpha, naive=False):
    """Propagate masses only for histories with no earlier rejection."""
    zero = (0, 0, 0)
    live = {(zero, zero): F(1)}
    crossed = F(0)
    null = [(0, (p, p))]
    for t in range(n):
        following = defaultdict(F)
        for rows, mass in live.items():
            conditional = law(rows)
            assert sum(conditional.values()) == 1
            for axis, x in product(range(2), range(3)):
                assert sum(v for z, v in conditional.items() if z[axis] == x) == p[x]
            for outcomes, probability in conditional.items():
                key = tuple(increment(c, y) for c, y in zip(rows, outcomes))
                following[key] += mass * probability
        live = {}
        for rows, mass in following.items():
            ratio = prod(predictive(c) / fitted(c, p) for c in rows)
            reject = ratio * alpha**(1 if naive else 2) >= 1
            if not naive:
                assert reject == (select(rows, null, 0, alpha) == 1)
            if reject:
                crossed += mass
            else:
                live[rows] = mass
        assert sum(live.values()) + crossed == 1
        if not naive:
            assert crossed <= alpha
    return crossed


def run():
    c = (50, 40, 10)
    tree = (F(1, 2), F(1, 4), F(1, 4))
    gamma, z = F(4, 7), F(3, 10)
    hybrid = (gamma * (1-z) + z/3, (1-gamma) * (1-z) + z/3, z/3)
    assert hybrid == (F(1, 2), F(2, 5), F(1, 10))
    assert fitted(c, tree) == tree_supremum(c)
    assert predictive(c) > 267 * tree_supremum(c)
    assert tree_test([c]) and select([c], [(0, [tree]), (1, [hybrid])], 1) == 1
    assert select([c], [(0, [tree])], 3) == 4
    assert select([c, (100, 0, 0)], [(0, [tree, tree])], 0, weights=[1, 0]) == 1
    assert not tree_test([(6, 0, 0)])
    assert not tree_test([(0, 0, 0)])
    for n in range(7):
        for seq in product(range(3), repeat=n):
            row, prob = (0, 0, 0), F(1)
            for x in seq:
                prob *= F(row[x] + 1, sum(row) + 3)
                row = increment(row, x)
            assert prob == predictive(row)
            if n:
                sat = prod(F(k, n)**k for k in row)
                assert prob <= sat <= prob * comb(n+2, 2)
                assert tree_supremum(row) <= sat
    p = (F(4, 5), F(1, 10), F(1, 10))
    copied = {(i, i): x for i, x in enumerate(p)}
    independent = {(i, j): p[i] * p[j] for i, j in product(range(3), repeat=2)}
    alpha = F(1, 10)
    valid = alarm_probability(p, lambda _: copied, 8, alpha)
    naive = alarm_probability(p, lambda _: copied, 8, alpha, naive=True)
    assert valid <= alpha < naive
    adaptive = alarm_probability(p, lambda h: copied if h[0][0] % 2 == 0 else independent, 6, alpha)
    joint = {(i-1, j-1): v for (i, j), v in msc_joint(F(1, 4), F(1, 2)).items()}
    active = (F(5, 6), F(1, 12), F(1, 12))
    msc = alarm_probability(active, lambda _: joint, 5, alpha)
    print("Exact first crossing probabilities", valid, naive, adaptive, msc)
    print("Tree supremum, hybrid mixture, predictive regret and repeated looks passed.")


if __name__ == "__main__":
    run()
