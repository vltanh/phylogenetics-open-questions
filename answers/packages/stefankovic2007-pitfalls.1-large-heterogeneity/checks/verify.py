"""Certify the JC corner score bound by an exact dyadic cover."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import prod
from random import Random

SCALE = 256
WEIGHTS = (8, 12, 12, 12, 24, 12, 24, 24)
VERTEX_CHOICES = tuple(product(range(2), repeat=5))


def active_rows():
    weights = Counter()
    for pattern in product(range(4), repeat=4):
        weight = int(pattern[0] == pattern[3]) + int(pattern[1] == pattern[2])
        if weight:
            labels = {}
            code = tuple(labels.setdefault(x, len(labels)) for x in pattern)
            weights[code] += weight
    return weights


ROWS = tuple(active_rows())


@lru_cache(maxsize=100000)
def vertex_numerators(point):
    *pendants, internal = point
    kernel = [(SCALE + 3 * r, SCALE - r) for r in pendants]
    output = []
    for x, y, z, w in ROWS:
        left = [kernel[0][i != x] * kernel[1][i != y] for i in range(4)]
        right = [kernel[2][i != z] * kernel[3][i != w] for i in range(4)]
        shared = sum(a * b for a, b in zip(left, right, strict=True))
        numerator = (SCALE - internal) * sum(left) * sum(right) + 4 * internal * shared
        output.append(numerator)
    return tuple(output)


def direct_numerator(point, pattern):
    def entry(a, b, r):
        return SCALE + (3 if a == b else -1) * r
    return sum(
        entry(a, pattern[0], point[0]) * entry(a, pattern[1], point[1])
        * entry(b, pattern[2], point[2]) * entry(b, pattern[3], point[3])
        * entry(a, b, point[4])
        for a, b in product(range(4), repeat=2)
    )


def verify_cover():
    threshold = 5**160 * 2**5356
    remaining = [((0,) * 5, (SCALE,) * 5)]
    accepted = 0
    splits = 0
    while remaining:
        low, high = remaining.pop()
        values = (
            vertex_numerators(tuple(high[i] if bit else low[i] for i, bit in enumerate(choice)))
            for choice in VERTEX_CHOICES
        )
        upper = prod(max(column)**weight
                     for column, weight in zip(zip(*values), WEIGHTS, strict=True))
        if upper < threshold:
            accepted += 1
            continue
        axis = max(range(5), key=lambda i: high[i] - low[i])
        middle = (low[axis] + high[axis]) // 2
        assert low[axis] < middle < high[axis], (low, high, upper)
        remaining.append((low, high[:axis] + (middle,) + high[axis + 1:]))
        remaining.append((low[:axis] + (middle,) + low[axis + 1:], high))
        splits += 1
    assert (accepted, splits) == (5401, 5400)
    return accepted, splits


def main():
    weights = active_rows()
    assert tuple(weights.values()) == WEIGHTS
    assert sum(WEIGHTS) == 128
    reference = prod(
        Fraction(5 ** (int(y[0] == y[3]) + int(y[1] == y[2])), 1024)**weight
        for y, weight in weights.items()
    )
    assert reference == Fraction(5**160, 2**1280)
    rng = Random(20261203)
    for _ in range(100):
        point = tuple(rng.randrange(SCALE + 1) for _ in range(5))
        assert vertex_numerators(point) == tuple(direct_numerator(point, y) for y in ROWS)
    assert Fraction(81, 400) - Fraction(1, 399) > Fraction(3087, 16000)
    assert Fraction(24, 25) * Fraction(4705, 10000) > Fraction(9, 20)
    assert Fraction(499, 500) * Fraction(1247, 1250)**4 > Fraction(64, 65)
    accepted, splits = verify_cover()
    print(f"Accepted {accepted} exact dyadic boxes from {splits} splits")
    print("800 independent numerator checks and three rational parameter bounds")


if __name__ == "__main__":
    main()
