"""Numerical reconstruction from raw triples and independent generator checks."""

import math
from fractions import Fraction as Q

import numpy as np
from regions import labels
from verify import gtr_patterns, segment


def solve(left, right, fn, target):
    """Bracketed interpolation with increasing or decreasing endpoint values."""
    sign = 1 if fn(left) < fn(right) else -1
    assert sign * (fn(left) - target) < 0 < sign * (fn(right) - target)
    for _ in range(90):
        mid = (left + right) / 2
        if sign * (fn(mid) - target) < 0:
            left = mid
        else:
            right = mid
    return (left + right) / 2


def generator(k, e):
    """Construct the generator from exchange rates and check normalization."""
    matrix = np.full((k, k), e / k)
    matrix[0, 1] += (1 - e) / 2
    matrix[1, 0] += (1 - e) / 2
    np.fill_diagonal(matrix, 0)
    assert np.all(matrix[np.triu_indices(k, 1)] > 0)
    np.fill_diagonal(matrix, -matrix.sum(axis=1))
    scale = -matrix.trace()
    q = matrix / scale
    assert abs(scale - (1 + (k - 2) * e)) < 1e-12
    assert np.max(np.abs(q.sum(axis=0))) < 1e-12 and abs(q.trace() + 1) < 1e-12
    values, vectors = np.linalg.eigh(q)
    return -scale * values, vectors


def kernel(k, e, N, age):
    """Integrate the pair transition over the entire ancestral population."""
    rates, vectors = generator(k, e)
    return (vectors * (np.exp(-age * rates) / (1 + rates * N))) @ vectors.T


def age(N, value):
    result = -math.log((1 + N) * value)
    assert result > 0
    return result


def tree(k, x, y):
    x, y = x ** (1 / (k - 1)), y ** (1 / (k - 1))
    d = min(1 - x, (x - y) / 2, y) / 2
    N = (1 - x - d) / (2 * (x + d))
    A, B, C, D = [kernel(k, 1, N, age(N, v)) for v in (x + d, x - d, y + d, y - d)]
    return (A + B) / 2, (C + D) / 2, (C + D) / 2


def skew(k, x, y, z):
    x, y, z = [t ** (1 / (k - 1)) for t in (x, y, z)]
    q = ((y - x) / (1 - z) + x / z) / 2
    g, j = (x - q * z) / (1 - q), z + (y - x) / q
    assert 0 < q < 1 and 0 < g < z < j < 1
    N = (1 - j) / (2 * j)
    G, H, J = [kernel(k, 1, N, age(N, v)) for v in (g, z, j)]
    return q * H + (1 - q) * G, q * J + (1 - q) * G, H


def balanced(k, x, y, z):
    q = ((x - z) + (1 - y)) / (2 * (1 - z))
    assert 0 < q < 1
    for n in range(1, 50):
        e = 2.0**-n
        T = -math.log((1 + e) * (1 + e**2) ** (k - 2) * z) / (1 + (k - 2) * e)
        if T <= 0:
            continue
        G = kernel(k, e, e, T)

        def arm(v, target, e=e, G=G, T=T):
            def matrix(t):
                return v * kernel(k, e, e, t) + (1 - v) * G

            def det(t):
                return np.linalg.det(matrix(t))

            if det(0) <= target:
                return None
            t = solve(0, T, det, target)
            assert 0 < t < T
            return matrix(t)

        A = arm(q, x)
        B = arm(1 - q, y)
        if A is not None and B is not None:
            return A, B, G
    raise AssertionError("No interior balanced parameters found.")


def triangle(k, x, y):
    x, y = [t ** (1 / (k - 1)) for t in (x, y)]
    h = (1 + max(x, y, y**2 / x)) / 2
    g = min(y, x - y**2 / h) / 2
    q = (y - g) / (h - g)
    N = (1 - h) / (2 * h)
    s, T = age(N, h), age(N, g)
    a, b = s / 3, 2 * s / 3

    def stem(r):
        W = q**2 * h + (1 - q) ** 2 * segment(1, s, T, r, g) + 2 * q * (1 - q) * g
        return (segment(1, a, s, r, W) + segment(1, b, s, r, W)) / 2

    upper = 1
    while stem(upper) <= x:
        upper *= 2
        assert upper < 2**80
    r = solve(0, upper, stem, x)
    assert 0 < a < b < s < T and 0 < r and 0 < q < 1
    # gtr_patterns takes an arbitrary reversible class at unit mutation clock.
    # Scaling ages by (k-1)/2 requires the reciprocal scaling of hazards.
    unit = (k - 1) / 2
    rates = tuple(h / unit for h in (r, r, r, 1 / N, 1 / N))
    args = [np.full(k, 1 / k), np.ones((k, k))]
    matrices = []
    for t in (a, b):
        times = tuple(v * unit for v in (t, s, s, T))
        matrices.append(gtr_patterns(*args, times, rates, q))
    A, B = np.mean(matrices, axis=0) * k
    return A, B, B


def verify():
    assert not labels(Q(1, 4), Q(1, 2), Q(1, 2))["triangle"]
    assert not labels(Q(1, 2), Q(1, 4), Q(1, 4), True)["triangle"]
    assert not labels(Q(3, 4), Q(1, 2), Q(1, 4))["balanced"]
    assert not labels(Q(1, 4), Q(1, 2), Q(1, 2))["skew"]
    assert not labels(Q(1, 3), Q(1, 3), Q(1, 3), True)["tree"]
    assert labels(Q(1, 3), Q(1, 3), Q(1, 3), True)["triangle"]
    assert labels(Q(1, 7), Q(1, 7), Q(5, 7), True)["balanced"]
    assert not labels(Q(2, 3), Q(2, 3), Q(1, 4))["balanced"]
    assert labels(Q(4, 9), Q(4, 9), Q(1, 16))["balanced"]
    rng = np.random.default_rng(1302022)
    for k in (2, 3, 4, 8):
        for _ in range(15):
            g = rng.uniform(0.05, 0.55)
            q = rng.uniform(0.1, 0.9)
            a, b = rng.uniform(0.1, 0.9, 2)
            X, Y = g + q * a * (1 - g), g + (1 - q) * b * (1 - g)
            u, v = rng.uniform(0.2, 0.8, 2)
            w = rng.uniform(u * v, min(u, v))
            r = rng.uniform(g**2, 1)
            for label, coords, matrices in (
                ("tree", (X, g, g), tree(k, X, g)),
                ("balanced", (X, Y, g), balanced(k, X, Y, g)),
                ("skew", (w, u, v), skew(k, w, u, v)),
                ("triangle", (r, g, g), triangle(k, r, g)),
            ):
                assert labels(*coords)[label]
                for value, matrix in zip(coords, matrices, strict=True):
                    assert matrix.shape == (k, k) and matrix.min() > 0
                    assert np.max(np.abs(matrix.sum(axis=0) - 1)) < 4e-12
                    assert abs(value - np.linalg.det(matrix)) < 5e-12


if __name__ == "__main__":
    verify()
    print("Exact boundaries and reconstructed pattern determinants passed.")
