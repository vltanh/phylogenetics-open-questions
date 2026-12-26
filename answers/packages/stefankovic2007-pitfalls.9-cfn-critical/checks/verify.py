"""Replay exact CFN moment and Fisher-profile checks with rational arithmetic."""

from fractions import Fraction as F
from itertools import product
from math import prod

LEAVES = range(4)
PATTERNS = tuple((0,) + tail for tail in product((0, 1), repeat=3))
SPLITS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
PAIR_ORDER = sum(SPLITS, ())
ALL_ORDER = PAIR_ORDER + (tuple(LEAVES),)


def sign(pattern, subset):
    return (-1) ** sum(pattern[i] for i in subset)


def flip_distribution(inside, pendant, alpha):
    probabilities = pendant + (alpha,)
    folded = dict.fromkeys(PATTERNS, F(0))
    for flips in product((0, 1), repeat=5):
        mass = prod(p if flip else 1 - p for p, flip in zip(probabilities, flips))
        leaves = tuple(flips[i] ^ (flips[4] if i not in inside else 0) for i in LEAVES)
        folded[tuple(bit ^ leaves[0] for bit in leaves)] += mass
    assert sum(folded.values()) == 1
    return folded


def moment(distribution, subset):
    return sum(distribution[y] * sign(y, subset) for y in PATTERNS)


def model_checks(c, x):
    v = (1 - 2 * c) ** 2
    z = 4 * x ** 2
    A, B = v - z, v + z
    alpha_c = z / B
    assert alpha_c == x ** 2 / ((F(1, 2) - c) ** 2 + x ** 2)
    u, w = c + x, c - x
    for alpha in (F(0), alpha_c, F(1, 2), F(1, 8)):
        t = 1 - 2 * alpha
        p = flip_distribution((0, 1), (u, w, w, u), alpha)
        q = flip_distribution((0, 1), (w, u, u, w), alpha)
        data = {y: (p[y] + q[y]) / 2 for y in PATTERNS}
        moments = [moment(data, subset) for subset in ALL_ORDER]
        assert moments == [A, A, t * A, t * A, t * B, t * B, A ** 2]
        assert moments[0] * moments[1] - moments[2] * moments[3] == A ** 2 * (1 - t ** 2)
        for outcome in PATTERNS:
            swapped = (outcome[2], outcome[1], outcome[0], outcome[3])
            swapped = tuple(bit ^ swapped[0] for bit in swapped)
            if alpha == alpha_c:
                assert data[outcome] == data[swapped]
        wrong = flip_distribution((0, 3), (u, w, w, u), alpha)
        a, b, c1, d, _, _, _ = (moment(wrong, subset) for subset in ALL_ORDER)
        assert a * b == c1 * d


def fisher_checks(s):
    v = s ** 2
    star = flip_distribution((0, 1), ((1 - s) / 2,) * 4, F(0))
    E = [{y: F(sum(sign(y, pair) for pair in pairs), 8) for y in PATTERNS} for pairs in SPLITS]
    E4 = {y: F(sign(y, tuple(LEAVES)), 8) for y in PATTERNS}
    common = {y: sum(e[y] for e in E) + 2 * v * E4[y] for y in PATTERNS}

    def inner(a, b):
        return sum(a[y] * b[y] / star[y] for y in PATTERNS)

    project = {y: inner(E[0], common) / inner(common, common) * common[y] for y in PATTERNS}
    residuals = [{y: e[y] - project[y] for y in PATTERNS} for e in E]
    d = inner(residuals[0], residuals[0])
    o = inner(residuals[0], residuals[1])
    p0, p1, p2 = (1 + 6 * v + v ** 2) / 8, (1 - v ** 2) / 8, (1 - v) ** 2 / 8
    c = (3 + v) / (16 * p0) + (1 - v) / (16 * p2)
    norm = (3 + v) ** 2 / (16 * p0) + 3 * (1 - v) ** 2 / (16 * p2) + 4 * v ** 2 / (16 * p1)
    assert d == (1 / p0 + 3 / p2) / 16 - c ** 2 / norm
    assert o == (1 / p0 - 1 / p2) / 16 - c ** 2 / norm
    assert o < 0 and d + o > 0 and d - o > 0
    for beta in (F(0), 1 / (2 * v), 1 / v, 3 / (2 * v), 3 / v):
        drift = {y: -2 * v * beta * E[1][y] + (2 - 2 * v * beta) * E[2][y] for y in PATTERNS}
        normals = [{y: -2 * v * sum(residuals[j][y] for j in range(3) if j != i)
                    for y in PATTERNS} for i in (0, 2)]
        lam1, lam3 = (inner(drift, n) for n in normals)
        assert lam1 == -2 * v * (d + o) * (2 - 4 * v * beta)
        assert lam3 == -2 * v * ((-2 * v * beta) * (d + o) + (2 - 2 * v * beta) * (2 * o))
        assert lam1 - lam3 == 4 * v * (d - o) * (v * beta - 1)
        gain = max(0, lam1) ** 2 - max(0, lam3) ** 2
        assert (gain > 0) == (v * beta > 1)
        assert (gain < 0) == (v * beta < 1)


if __name__ == "__main__":
    for i in range(1, 20):
        c = F(i, 40)
        x_max = min(c, F(1, 2) - c)
        for scale in (F(1, 8), F(1, 2), F(7, 8)):
            model_checks(c, scale * x_max)
        fisher_checks(1 - 2 * c)
    print("Passed 228 direct CFN law checks and 95 exact Fisher-profile checks")
