"""Exact arithmetic for the fixed-pendant criterion and quartet orientation."""

from fractions import Fraction as Q
from itertools import permutations

import sympy as S


def criterion(v, a2, b2, c2, d2):
    if not (v > 1 and a2 * v < 1 and b2 < v and c2 < v and d2 < 1):
        return False
    p, q = (z * (v - 1) / (v - z) for z in (b2, c2))
    return p + q < 1 and any(4 * d2 * (d2 * v - 1) * t * (1 - t) < (1 - d2) ** 2 * v for t in (p, q))


def placements(k, f, g, a, b, c, d):
    """Return feasible (opposite, side, side, hybrid) label orders."""
    values = [a, b * f, c * g, d]
    v = f * g / k
    if v <= 1:
        return
    for i, j, m, n in permutations(range(4)):
        if i + n != 3:
            continue
        A, B, C, D = [values[p] ** 2 for p in (i, j, m, n)]
        if i in (1, 2):
            A, B, C, D = A / v, B * v, C * v, D / v
        if criterion(v, A, B, C, D):
            yield tuple("ABCD"[p] for p in (i, j, m, n))


def main():
    if not __debug__:
        raise SystemExit("Run Python with assertions enabled.")
    family = (Q(1, 196), Q(5, 14), Q(5, 14), Q(1, 20), Q(1, 2), Q(1, 2))
    assert set(placements(*family, Q(4, 5))) == {tuple("ABCD"), tuple("ACBD")}
    assert not set(placements(*family, Q(19, 20)))
    assert len(set(placements(*family, Q(5, 56)))) == 8
    v, r, d = S.symbols("v r d", positive=True)
    z = r * (1 - r)
    p = r * (v - 1 + r)
    q = (1 - r) * (v - r)
    assert S.expand(p + q - v + 2 * z) == 0
    gap = ((1 - d**2) * v + 2 * d**2 * z) ** 2 - 4 * d**4 * p * q
    assert S.expand(gap - v * ((1 - d**2) ** 2 * v - 4 * d**2 * (d**2 * v - 1) * z)) == 0
    x, y, left, right, gamma, a, b, c = S.symbols("x y left right gamma a b c")
    ab, ac, ad, bc, bd, cd = (
        a * b * x,
        a * c * y,
        a * d * (gamma * x * left + (1 - gamma) * y * right),
        b * c * x * y,
        b * d * (gamma * left + (1 - gamma) * x * y * right),
        c * d * (gamma * x * y * left + (1 - gamma) * right),
    )
    fourth = a * b * c * d * (gamma * y * left + (1 - gamma) * x * right)
    assert S.expand(fourth - ab * cd - ac * bd + ad * bc) == 0
    print("PASS fixed-pendant examples, polynomial elimination and fourth character")


if __name__ == "__main__":
    main()
