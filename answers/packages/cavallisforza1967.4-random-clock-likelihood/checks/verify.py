"""Exact algebra and independent numerical checks for shared random Brownian clocks."""

from fractions import Fraction as F
from itertools import product
from math import exp, fsum, isclose, log
from random import Random
from clock import (
    covariance,
    edges,
    epoch_queries,
    fit_weights,
    joint_log_density,
    probes,
    realize_calendar,
    realize_planar,
    tip_log_density,
)


def close(a, b, tol=1e-9):
    assert isclose(a, b, abs_tol=tol, rel_tol=tol), (a, b)


def dot(q, w):
    return sum(q[k] * w[k] for k in q)


def phi(tree, bank, w, ts):
    q = probes(tree, ts)
    return fsum(v * exp(-dot(q, c)) for c, v in zip(bank, w))


def geometry():
    gen = Random(1967)
    for tree in [(0, 1), ((0, 1), 2), ((0, 1), (2, 3)), (((0, 1), 2), (3, 4))]:
        for _ in range(20):
            lengths = {e: gen.uniform(0.9, 1.1) for e in edges(tree)}
            q = probes(tree, realize_planar(tree, lengths))
            for e, v in lengths.items():
                close(q[e], v * v / 2)
    for a, b in product(range(-9, 10), repeat=2):
        z, x, y = F((a + b) ** 2, 2), F(a * a, 2), F(b * b, 2)
        assert (z - x - y) ** 2 - 4 * x * y == 0
    cs = [
        {(0, 1), (2, 3, 4)},
        {(0,), (1,), (2, 3, 4)},
        {(0,), (1,), (2,), (3, 4)},
        {(0,), (1,), (2,), (3,), (4,)},
    ]
    base = [1.0, 3.0, -1.0, -5.0, 2.0]
    vals = epoch_queries(cs, base)
    signs = [1, -1, 1, -1]
    for _ in range(25):
        v = [p + gen.uniform(-0.02, 0.02) for p in vals]
        inv = realize_calendar(cs, v, signs, sum(base))
        for a, b in zip(epoch_queries(cs, inv), v):
            close(a, b)
    print(
        "80 constructive planar realizations, 361 exact scalar identities, 25 shared-calendar local inversions."
    )


def identify():
    tree = ((0, 1), 2)
    es = edges(tree)
    atoms = [dict(zip(es, p)) for p in product((0.35, 0.9), repeat=len(es))]
    weights = [1 / len(atoms)] * len(atoms)
    v = lambda i, s: [s * int(i == j) for j in range(3)]
    s = 0.7

    def rootdepth(i, j):
        a, b = v(i, s), v(j, s)
        return (
            phi(tree, atoms, weights, [a])
            * phi(tree, atoms, weights, [b])
            / phi(tree, atoms, weights, [[x - y for x, y in zip(a, b)]])
        ) ** 0.5

    single = (exp(-0.35 * s * s / 2) + exp(-0.9 * s * s / 2)) / 2
    close(rootdepth(0, 1), single)
    close(rootdepth(0, 2), 1)
    for i in range(3):
        close(phi(tree, atoms, weights, [v(i, s)]), single ** sum(i in e for e in es))
    # A correlated nonproduct mixture, with different relative lengths in each component.
    weights = [0.45, 0.55]
    bank = [dict(zip(es, [0.1, 0.5, 1.0, 0.3])), dict(zip(es, [2.0, 0.2, 0.1, 0.7]))]
    t = [1.0, 1.0, 1.0]
    q = probes(tree, [t])
    un = [p * exp(-dot(q, c)) for c, p in zip(bank, weights)]
    z = sum(un)
    K = [covariance(tree, c) for c in bank]
    h = 0.004
    for i, j in product(range(3), repeat=2):
        vals = 0
        for a, b in product((-1, 1), repeat=2):
            u = [h * (a * (i == k) + b * (j == k)) for k in range(3)]
            vals += a * b * log(phi(tree, bank, weights, [t, u]))
        estimate = -vals / (4 * h * h)
        target = sum(p * m[i][j] for p, m in zip(un, K)) / z
        close(estimate, target, 2e-5)
    print(
        "Independent-transform edge recovery and all nine derivatives of a nonproduct tilted covariance."
    )


def fitting():
    T = ((0, 1), 2)
    es = edges(T)
    bank = [dict(zip(es, [0.2, 0.35, 0.5, 0.25])), dict(zip(es, [0.85, 0.1, 0.3, 1.2]))]
    data = [
        [[0.25, -0.1, 0.15], [0.25, 0.18, 0.23]],
        [[1.35, -0.57, 1.6], [-0.15, 1.4, 1.2]],
        [[0.27, 0.19, 0.1], [-0.07, 0.32, -0.25]],
        [[0.76, 0.05, -1.27], [0.19, -0.15, 0.9]],
    ]
    table = [[tip_log_density(T, c, X, [0.0, 0.0]) for c in bank] for X in data]
    w, ell, gap = fit_weights(table)
    grid = max(
        sum(
            log(exp(row[0]) * i / 10000 + exp(row[1]) * (1 - i / 10000))
            for row in table
        )
        for i in range(10001)
    )
    assert 0 < w[0] < 1 and gap < 1e-7 and grid <= ell + 1e-10 and ell - grid < 1e-6
    # The two sister tips have a bivariate normal block, tip 2 is independent.
    from math import pi

    for clk, row in zip(bank, table[0]):
        a, b, u, c = [clk[e] for e in es]
        det = (a + u) * (b + u) - u * u
        ref = 0.0
        for x, y, z in data[0]:
            ref -= 0.5 * (
                3 * log(2 * pi)
                + log(c * det)
                + ((b + u) * x * x - 2 * u * x * y + (a + u) * y * y) / det
                + z * z / c
            )
        close(row, ref)
    positions = {
        (0, 1): [0.4, -0.3],
        (0,): [0.25, -0.1],
        (1,): [-0.1, 0.3],
        (2,): [0.15, -0.5],
    }
    got = joint_log_density(T, bank[0], positions, [0.0, 0.0])
    expected = 0.0
    for C, x in positions.items():
        parent = positions[(0, 1)] if C in [(0,), (1,)] else [0.0, 0.0]
        v = bank[0][C]
        expected -= log(2 * pi * v) + sum((a - b) ** 2 for a, b in zip(x, parent)) / (
            2 * v
        )
    close(got, expected)
    print(
        "Four-block two-regime weights",
        *(round(x, 9) for x in w),
        "log likelihood",
        round(ell, 9),
        "certified optimization gap to floating-point precision",
        format(gap, ".3g")
    )


if __name__ == "__main__":
    geometry()
    identify()
    fitting()
