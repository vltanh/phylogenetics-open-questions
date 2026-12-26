"""Cross-check the grid against the link law summed over hidden boundaries."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod

import fragment as model


def words(n):
    return ["".join(x) for x in product("01", repeat=n)]


def times(a, b):
    return [[sum(s * t for s, t in zip(row, col, strict=True))
             for col in zip(*b, strict=True)] for row in a]


def identity():
    return [[F(i == j) for j in range(4)] for i in range(4)]


def interpolate(c):
    """Evaluate the exponential by polynomial interpolation on the generator."""
    rates = (0, 5, 7, 16)
    eye = identity()
    rows = range(4)
    q = [[-4, 2, 2, 0], [2, -7, 0, 5], [2, 0, -7, 5], [0, 5, 5, -10]]
    ans = [[F(0)] * 4 for _ in rows]
    for d in rates:
        matrix = identity()
        for h in rates:
            if d != h:
                matrix = times(matrix, [[(q[i][j] + h * eye[i][j]) / (h - d)
                                         for j in rows] for i in rows])
        for i, j in product(rows, repeat=2):
            ans[i][j] += matrix[i][j] / 2**(c * d)
    return ans


PAIRS = {c: interpolate(c) for c in (1, 2)}


def unfurled(a, b, c):
    length = len(a)
    flank = length // 4
    widths = [2] * flank + [length % 4] + [2] * flank
    p = F(1)
    i = 0
    for w in widths:
        if w == 2:
            p *= PAIRS[c][int(a[i:i+w], 2)][int(b[i:i+w], 2)]
        else:
            for j in range(i, i + w):
                p *= (1 + (1 if a[j] == b[j] else -1) * F(1, 4**c)) / 2
        i += w
    return p


@cache
def change(a, b):
    return sum(F(c, 3) * (5 * unfurled(a, b, c) + 3 * unfurled(a[::-1], b, c)) / 8
               for c in (1, 2))


@cache
def splits(x):
    if not x:
        return [()]
    return [(x[:j],) + tail for j in range(1, len(x) + 1) for tail in splits(x[j:])]


@cache
def born(blocks):
    return prod((F(2, 3) * F(1, 3)**(len(a)-1) * F(1, 2**len(a))
                 for a in blocks), start=F(1))


@cache
def links(x, y, cap):
    if not x:
        return F(not y)
    ans = F(2, 3) * links(x[1:], y, cap)
    for k in range(1, len(y) + 1):
        value = F(1, 12) * born(y[:k])
        if len(x[0]) == len(y[0]) and len(x[0]) <= cap:
            value += F(1, 4) * change(x[0], y[0]) * born(y[1:k])
        ans += value * F(2, 3**k) * links(x[1:], y[k:], cap)
    return ans


def direct(x, y, cap):
    value = F(0)
    for left in splits(x):
        start = F(1, 2**(len(left)+1)) * born(left)
        for right in splits(y):
            for k in range(len(right) + 1):
                immortal = F(2, 3**(k+1)) * born(right[:k])
                value += start * immortal * links(left, right[k:], cap)
    return value


def check():
    for c, matrix in PAIRS.items():
        for i, row in enumerate(matrix):
            assert min(row) >= 0 and sum(row) == 1
            for j, value in enumerate(row):
                assert value == model.tile(words(2)[i], words(2)[j], c)
    for n in range(9):
        marginal = sum(F(1, 2**(len(b)+1)) * born(b) for b in splits("0"*n))
        assert marginal == model.marginal(n)
        for cap in range(n+1):
            omitted = sum(F(1, 2**(len(b)+1)) * born(b) *
                          (1 - F(3, 4)**sum(len(a) > cap for a in b)) for b in splits("0"*n))
            assert 0 <= omitted <= marginal * model.drop_bound(n, cap)

    short = [w for n in range(4) for w in words(n)]
    extra = [("1011", "0010"), ("00110", "111010"), ("001011", "100101"),
             ("1100100", "0110001"), ("00000001", "10000000")]
    for x, y in list(product(short, repeat=2)) + extra:
        k = min(len(x), len(y))
        p = model.likelihood(x, y)
        assert p == model.likelihood(y, x) == direct(x, y, k)
        for cap in {0, k // 2}:
            q = model.likelihood(x, y, cap)
            assert q == direct(x, y, cap)
            assert 0 <= p-q <= model.marginal(len(x)) * model.drop_bound(len(x), cap)
    print("Link histories, endpoint exchange, cell kernels and cutoff bounds passed.")


if __name__ == "__main__":
    check()
