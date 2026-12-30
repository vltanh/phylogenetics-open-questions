#!/usr/bin/env python3
"""Exact regression checks for the displayed certificates; not a universal proof."""
from fractions import Fraction as F
from itertools import combinations


def distance(x, y):
    diffs = [a - b for a, b in zip(x, y)]
    return max(diffs) - min(diffs)


def projection(u, v, x):
    a = min(t - p for t, p in zip(x, u))
    b = min(t - q for t, q in zip(x, v))
    return tuple(max(p + a, q + b) for p, q in zip(u, v)), a, b


def equivalent(x, y):
    return len({a - b for a, b in zip(x, y)}) == 1


def embed(H, k, p):
    return (H - k + p[1], H, H, H, H, H - k + p[2])


def residual(a, b, p):
    values = sorted((F(0), p[1] - a, p[2] - b))
    return values[-1] - values[-2]


def line_contains(a, b, p):
    values = (F(0), p[1] - a, p[2] - b)
    return values.count(max(values)) >= 2


def assert_ultrametric(core, H, n):
    pairs = list(combinations(range(4), 2))
    distances = dict(zip(pairs, core))
    for i, j in combinations(range(n), 2):
        if j >= 4:
            distances[i, j] = H + j - 3
        assert distances[i, j] > 0
    for i, j, k in combinations(range(n), 3):
        triple = [distances[i, j], distances[i, k], distances[j, k]]
        assert triple.count(max(triple)) == 2  # fully resolved on every triple
        if k >= 4:
            assert distances[i, j] < distances[i, k] == distances[j, k]
    return tuple(distances[p] for p in combinations(range(n), 2))


def check(h, r, s):
    assert 0 < h < r < s
    A, Qr, Qs, Rr, Rs = (0, -h, -h), (0, 0, -r), (0, 0, -s), (0, -r, 0), (0, -s, 0)
    data = (A, Qr, Qs, Rr, Rs)
    best = ((0, 0, 0), Qr, Qs, Rr, Rs)
    centered = (A, Qr, Qs, (0, -r, -h), (0, -s, -h))
    assert distance(Qr, Rr) == 2 * r and distance(Qs, Rs) == 2 * s
    assert sum(distance(x, A) for x in data) == 2 * r + 2 * s
    for endpoints, fit, expected in (((Qs, Rs), best, h), ((Qs, (0, -s, -h)), centered, 2 * h)):
        actual = []
        for x, y in zip(data, fit):
            projected, a, b = projection(*endpoints, x)
            assert equivalent(projected, y)
            assert all(a <= xx - uu for xx, uu in zip(x, endpoints[0]))
            assert all(b <= xx - vv for xx, vv in zip(x, endpoints[1]))
            actual.append(distance(x, projected))
        assert sum(actual) == expected
    # One representative in each sign region, including all region boundaries.
    coords = (F(0), h / 2, h, -h / 2, -h, -r, -s)
    for a in coords:
        for b in coords:
            losses = [residual(a, b, x) for x in data]
            assert losses[0] + losses[1] + losses[3] >= h
            if line_contains(a, b, A):
                assert sum(losses) >= 2 * h
    H, k = s + 2, F(1)
    full = tuple(embed(H, k, p) for p in data)
    assert len(set(full)) == 5
    for x in full:
        assert 0 < x[0] < H and 0 < x[5] < H
        assert x[1] == x[2] == x[3] == x[4] == H
    for i, j in combinations(range(5), 2):
        assert distance(full[i], full[j]) == distance(data[i], data[j])
    for n in (4, 5, 6, 10):
        lifted = tuple(assert_ultrametric(x, H, n) for x in full)
        assert sum(distance(x, lifted[0]) for x in lifted) == 2 * r + 2 * s
        u, v = lifted[2], lifted[4]
        assert sum(distance(x, projection(u, v, x)[0]) for x in lifted) == h
    # Appended coordinates need not be pair distances or equal one another.
    background = (F(-20), F(4, 7), F(31), F(0))
    ext_data = tuple(x + background for x in full)
    ext_q = full[2] + background
    ext_r = full[4] + background
    ext_t = embed(H, k, (0, -s, -h)) + background
    assert sum(distance(x, projection(ext_q, ext_r, x)[0]) for x in ext_data) == h
    assert sum(distance(x, projection(ext_q, ext_t, x)[0]) for x in ext_data) == 2 * h


if __name__ == "__main__":
    parameters = [(h, h + a, h + a + b)
                  for h in (F(1, 3), F(1), F(7, 2))
                  for a in (F(1, 2), F(1), F(3))
                  for b in (F(1, 4), F(1), F(2))]
    for args in parameters:
        check(*args)
    print(f"PASS: {len(parameters)} exact parameter triples; canonical projection and distance certificates;")
    print("      1,323 line-region regression cases; binary ultrametric lifts for n=4,5,6,10;")
    print("      arbitrary fixed-coordinate lifts. No numerical optimizer used.")
