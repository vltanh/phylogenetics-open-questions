"""Derive the pair tests and the exceptional moment obstruction over the rationals."""

from functools import cache
from math import comb

import sympy as sp

u, v, w = sp.symbols("u v w")
cubic = 10*u**3 - 15*u**2 + 8*u - 1
exception = (175*u**2 + 22*u - 3)/176


@cache
def weight(i, j):
    if i > j:
        return weight(j, i)
    if i == j:
        return (None, sp.S.One, u, v, w)[i]
    if i + 1 == j:
        return weight(i, i) / 2
    return sp.expand(weight(i, j - 1) - weight(i + 1, j - 1))


@cache
def split(i, j):
    n = i + j
    scale = sum(comb(n - 1, k - 1) * weight(k, n - k) for k in range(1, n))
    assert sp.expand(scale - 1 - sum(weight(1, k) for k in range(2, n))) == 0
    return weight(i, j) / sp.expand(scale)


@cache
def clade(c, s):
    if s == 0:
        return sp.S.One
    return sp.factor(sum(comb(s, k) * split(c + k, s - k) * clade(c, k) for k in range(s)))


def comparison(i, j):
    def inside(a, b):
        return weight(a + 2, b) * clade(2, a) + weight(a, b + 2) * clade(2, b)
    r = i + j - 1
    return sp.factor(inside(i, j) * weight(1, r) - inside(1, r) * weight(i, j))


def reduce_cubic(expr):
    num, den = sp.cancel(expr.subs(v, exception)).as_numer_denom()
    return sp.rem(sp.expand(num * sp.invert(den, cubic, u)), cubic, u)


def check():
    a, b, c, d = [comparison(i, j).as_numer_denom()[0]
                  for i, j in ((2, 2), (2, 3), (2, 4), (3, 3))]
    resultant = sp.factor(sp.resultant(a, b, v))
    expected = -15*u*(u - 2)*(u - 1)*(2*u - 1)*(2*u + 1)*(5*u - 1)*(8*u - 1)*cubic
    assert sp.expand(resultant - expected) == 0
    assert sp.Poly(cubic, u).is_irreducible
    assert cubic.subs(u, sp.Rational(176, 1000)) < 0 < cubic.subs(u, sp.Rational(177, 1000))
    assert reduce_cubic(sp.solve(a, v)[0] - exception) == 0
    roots = [reduce_cubic(sp.solve(e, w)[0]) for e in (c, d)]
    assert reduce_cubic(roots[0] - roots[1]) != 0

    # Every root event, including those for larger deleted clades.
    for n in range(3, 8):
        for m in range(1, n - 1):
            for i in range(1, n - m):
                j = n - m - i
                joint = (split(m, i + j) * split(i, j) +
                         split(m + i, j) * clade(m, i) + split(i, m + j) * clade(m, j))
                assert reduce_cubic(joint - clade(m, i + j) * split(i, j)) == 0

    print("Resultant:", resultant)
    for pair, root in zip(((2, 4), (3, 3)), roots):
        print("Required third moment at", pair, sp.factor(root))
    print("The exceptional law passes through seven leaves and fails at eight.")


if __name__ == "__main__":
    check()
