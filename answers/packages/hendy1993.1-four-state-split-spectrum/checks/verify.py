"""Exact finite example of the joint transform and the partition obstruction."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod

states = tuple(range(4))
patterns = tuple(product(states, repeat=3))
sides = ({0, 1}, {1, 2}, {1})
changes = tuple(product(states, repeat=len(sides)))


def sign(a, b):
    return (-1) ** ((a & b).bit_count() % 2)


def xor(values):
    value = 0
    for item in values:
        value ^= item
    return value


def character(u, x):
    return prod(sign(a, b) for a, b in zip(u, x, strict=True))


def leaf_pattern(z):
    return tuple(xor(g for side, g in zip(sides, z, strict=True) if i in side)
                 for i in range(3))


def partition(x):
    anchored = (0,) + x
    return tuple(anchored.index(value) for value in anchored)


def transform(p):
    return {u: sum(p[x] * character(u, x) for x in patterns) for u in patterns}


# A joint edge weight that does not factor.
table = Counter()
weight = {z: (1 + int(z[0] == z[2]) + z[1] * z[2]) for z in changes}
for z in changes:
    table[leaf_pattern(z)] += weight[z]
spectral = transform(table)
for u in patterns:
    cut = tuple(xor(u[i] for i in side) for side in sides)
    assert spectral[u] == sum(weight[z] * character(cut, z) for z in changes)
assert transform(spectral) == {x: len(patterns) * table[x] for x in patterns}

# Compare every nonzero frequency against two full-support probability tables.
for u in patterns[1:]:
    i = next(j for j, a in enumerate(u) if a)
    bins_and_values = []
    for target in (1, -1):
        g = next(a for a in states[1:] if sign(u[i], a) == target)
        center = tuple(g if j == i else 0 for j in range(3))
        law = {x: Fraction(1 + int(x == center), len(patterns) + 1) for x in patterns}
        hist = Counter()
        for x, mass in law.items():
            hist[partition(x)] += mass
        assert min(law.values()) > 0 and sum(law.values()) == 1
        bins_and_values.append((hist, sum(law[x] * character(u, x) for x in patterns)))
    (a, pos), (b, neg) = bins_and_values
    assert a == b and pos != neg

print("Passed 64 transform and inverse coordinates and 63 positive-law partition examples.")
