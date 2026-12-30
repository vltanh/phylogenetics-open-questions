"""Rational quartet construction, open overlap and direct channel identities."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from random import Random

from certify import (
    PAIRS,
    A,
    B,
    pair_vector,
    pattern_law,
    recover_squared,
    smallest_slack,
    verify,
)


def ordered(q, i, j):
    return q[tuple(sorted((i, j)))]


def swap(q):
    order = (0, 1, 3, 2)
    return {pair: ordered(q, *(order[i] for i in pair)) for pair in PAIRS}


def split(v, a, w):
    p = v[0, 2] - w * a[0] * a[2] / 16
    s = v[0, 3] - w * a[0] * a[3] / 8
    numerator = p * v[1, 3] - s * v[1, 2]
    denominator = w * (p * a[1] * a[3] / 2 - s * a[1] * a[2] / 16)
    assert denominator > 0
    z = numerator / denominator
    assert 0 < z < 1
    b = (a[0] / 2, a[1] * z, a[2] / 8, a[3] / 2)
    assert all(0 < x < 1 for x in b)
    u = pair_vector(b, Q(1, 2), B)
    r = {p: (v[p] - w * u[p]) / (1 - w) for p in PAIRS}
    assert smallest_slack(r) > 0
    squares, internal = recover_squared(r)
    assert all(0 < x < 1 for x in (*squares, internal))
    assert pair_vector(squares, internal, A) == {p: r[p] ** 2 for p in PAIRS}
    assert {p: (1 - w) * r[p] + w * u[p] for p in PAIRS} == v
    return z, b, u, r


def binary_law(a, b, side):
    def channel(s, x, y):
        return (1 + s * x * y) / 2

    def probability(x):
        return sum(
            channel(b, u, v)
            / 2
            * prod(channel(a[i], u if i in side else v, xi) for i, xi in enumerate(x))
            for u, v in product((-1, 1), repeat=2)
        )

    result = {x: probability(x) for x in product((-1, 1), repeat=4)}
    assert result == pattern_law(pair_vector(a, b, side), prod(a))
    return result


def witness(a, b, w):
    v = pair_vector(a, b, A)
    z, target, u, r = split(v, a, w)
    assert z == 8 * b / (56 * b - 3 * w)
    h = r[0, 1] * r[2, 3]
    assert (1 - w) * h + w * prod(target) > prod(a) * (1 + w / 2)
    assert prod(target) == u[0, 2] * u[1, 3]
    p = binary_law(a, b, A)
    p1, p2 = pattern_law(r, h), binary_law(target, Q(1, 2), B)
    q = {x: (1 - w) * p1[x] + w * p2[x] for x in p}
    for mass in (p, p1, p2, q):
        assert sum(mass.values()) == 1 and min(mass.values()) > 0
    assert q[(1,) * 4] > p[(1,) * 4]
    assert sum(prod(x) * q[x] for x in q) == (1 - w) * h + w * prod(target)
    for i in range(4):
        for x in p:
            flip = (*x[:i], -x[i], *x[i + 1 :])
            assert p[x] + p[flip] == q[x] + q[flip]
    return p, q


def trial(a, b):
    s = (a[0], a[1], a[3], a[2])
    v = pair_vector(a, b, A)
    assert swap(v) == pair_vector(s, b, A)
    slack = min(smallest_slack(v), smallest_slack(swap(v)))
    w = slack * Q(9999, 80000)
    witness(a, b, w)
    witness(s, b, w)
    # A strictly nonadditive metric in both images.
    v[0, 2] += (w * prod(a) * b) ** 2 / 100
    assert v[0, 1] * v[2, 3] > v[0, 2] * v[1, 3] > v[0, 3] * v[1, 2]
    for i, j, k in combinations(range(4), 3):
        x, y, z = v[i, j], v[i, k], v[j, k]
        assert x * y < z and x * z < y and y * z < x
    split(v, a, w)
    split(swap(v), s, w)


def run():
    verify()
    rng = Random(1368)
    for _ in range(40):
        a = tuple(Q(rng.randrange(1, 100), 100) for _ in range(4))
        b = Q(rng.randrange(1, 100), 100)
        trial(a, b)
    trial((Q(1, 500), Q(99, 100), Q(1, 1000), Q(99, 100)), Q(1, 500))
    trial((Q(999, 1000),) * 4, Q(999, 1000))
    print("PASS prescribed weights, nonadditive overlap and binary hidden-state laws")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    run()
