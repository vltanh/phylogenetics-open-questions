"""Exact rational-function checks for the four-state likelihood crossing."""

from collections import Counter
from itertools import combinations, product
from math import prod

import sympy as sp

R = sp.Symbol("r")
Z = sp.Symbol("z")
COLORS = range(4)
LEAVES = range(4)
SPLITS = ((0, 1), (0, 2), (0, 3))
DIRECTION = (1, -1, -1, 1)


def canonical(pattern):
    names = {}
    return tuple(names.setdefault(state, len(names)) for state in pattern)


PATTERNS = Counter(canonical(p) for p in product(COLORS, repeat=4))


def raw_rows(pattern):
    kernels = [[1 if a == color else R for color in pattern] for a in COLORS]
    derivative = [[-3 if a == color else 1 for color in pattern] for a in COLORS]
    base = sum(prod(row) for row in kernels)
    common = sum(derivative[a][i] * prod(kernels[a][j] for j in LEAVES if j != i)
                 for a in COLORS for i in LEAVES)
    internal = [
        sum((-3 if a == b else 1) * prod(kernels[b if i in side else a][i] for i in LEAVES)
            for a, b in product(COLORS, repeat=2))
        for side in SPLITS
    ]
    mixed = sum(DIRECTION[i] * DIRECTION[j] * derivative[a][i] * derivative[a][j]
                * prod(kernels[a][k] for k in LEAVES if k not in (i, j))
                for a in COLORS for i, j in combinations(LEAVES, 2))
    return tuple(map(sp.expand, (base, common, *internal, mixed)))


def positive_on_unit_interval(rational):
    numerator, denominator = sp.fraction(sp.factor(rational))
    sign = 1
    for polynomial in (numerator, denominator):
        constant, factors = sp.factor_list(polynomial, R)
        assert constant != 0
        if constant < 0:
            sign *= -1
        for factor, exponent in factors:
            if factor == R - 1:
                sign *= (-1) ** exponent
            else:
                assert all(coefficient >= 0 for coefficient in sp.Poly(factor, R).all_coeffs())
    assert sign > 0


def verify_symbolic():
    rows = [(m, raw_rows(pattern)) for pattern, m in PATTERNS.items()]

    def inner(i, j):
        return sp.factor(sum(m * row[i] * row[j] / row[0] for m, row in rows))

    common = inner(1, 1)
    cross = inner(1, 2)
    assert cross == inner(1, 3) == inner(1, 4)
    b_raw = sp.factor(inner(2, 2) - cross ** 2 / common)
    o_raw = sp.factor(inner(2, 3) - cross ** 2 / common)
    m_raw = [sp.factor(inner(i, 5) - cross * inner(1, 5) / common) for i in (2, 3, 4)]
    assert m_raw[0] == m_raw[1]
    positive_on_unit_interval(b_raw)
    positive_on_unit_interval(-o_raw)
    positive_on_unit_interval(-m_raw[0])
    positive_on_unit_interval(m_raw[2] + m_raw[0])
    b = b_raw / (4 * (1 + 3 * R) ** 4)
    o = o_raw / (4 * (1 + 3 * R) ** 4)
    m = [value / (4 * (1 + 3 * R) ** 2) for value in m_raw]
    root = sp.factor((m[2] - m[0]) / (b - o))
    expected = (4 * (1 + 3 * R) ** 4 * (1 + 11 * R + 7 * R ** 2 + 13 * R ** 3) /
                ((1 - R) ** 2 * (1 + R) * (1 + 4 * R + 46 * R ** 2 + 20 * R ** 3 + 57 * R ** 4)))
    assert sp.cancel(root - expected) == 0
    return root, b, o, m


def jc(p, a, b):
    return 1 - 3 * p if a == b else p


def tree_law(pattern, side, pendants, internal):
    return sum(jc(internal, a, b) *
               prod(jc(pendants[i], a if i in side else b, pattern[i]) for i in LEAVES)
               for a, b in product(COLORS, repeat=2)) / 4


def check_benchmark(root, b, o, m):
    half = sp.Rational(1, 2)
    c = sp.Rational(1, 8)
    r = sp.Rational(1, 5)
    beta = root.subs(R, r)
    assert beta == sp.Rational(1792, 57)
    x = sp.Symbol("x")
    fit = []
    for i in (0, 2):
        rows = []
        for pattern, mult in PATTERNS.items():
            first = [c + x * direction for direction in DIRECTION]
            second = [c - x * direction for direction in DIRECTION]
            data = sp.Poly(sp.expand(half * (tree_law(pattern, SPLITS[0], first, beta * x ** 2)
                + tree_law(pattern, SPLITS[0], second, beta * x ** 2))), x)
            raw = raw_rows(pattern)
            den = 1 + 3 * r
            p, w, *internal = (raw[0].subs(R, r) / (4 * den ** 4),
                raw[1].subs(R, r) / (4 * den ** 3),
                *(value.subs(R, r) / (4 * den ** 4) for value in raw[2:5]))
            assert data.nth(0) == p and all(data.nth(j) == 0 for j in (1, 3, 5))
            rows.append((pattern, mult, p, w, internal[i], data.nth(2), data.nth(4)))
        gram = sp.zeros(2)
        normal = sp.zeros(2, 1)
        for _, mult, p, w, j, d, _ in rows:
            v = sp.Matrix([w, j])
            gram += mult * v * v.T / p
            normal += mult * d * v / p
        pendant, stem = gram.inv() * normal
        assert stem > 0
        order_three = 0
        for pattern, mult, p, w, j, d, e in rows:
            path = sp.Poly(sp.expand(tree_law(pattern, SPLITS[i], [c + Z * pendant] * 4, Z * stem)), Z)
            first, second = path.nth(1), path.nth(2)
            assert first == w * pendant + j * stem
            order_three += mult * ((e * first + (d - first) * second) / p
                - half * d * first ** 2 / p ** 2 + first ** 3 / (3 * p ** 2))
        fit.append(order_three)
    lam = (b * beta + m[0]).subs(R, r)
    derivative = (lam * (b - o) / b).subs(R, r)
    assert derivative > 0
    second_order = sp.cancel((fit[1] - fit[0]) / derivative)
    assert second_order == -sp.Rational(73405119954944, 43472636937)
    print(f"C=1/8: first coefficient {beta}, second coefficient {second_order}")
    return second_order


if __name__ == "__main__":
    assert len(PATTERNS) == 15 and sum(PATTERNS.values()) == 256
    root, b, o, m = verify_symbolic()
    check_benchmark(root, b, o, m)
    print("Verified all-C sign identities, the leading coefficient, and the exact benchmark")
