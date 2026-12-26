#!/usr/bin/env python3
"""Independent exact checks from the original exponential-gap construction.
No Lean invocation; finite checks are not a replacement for the induction proof.
"""
from fractions import Fraction as F
from itertools import product


def direct_moments(n):
    """Enumerate original coalescence-time first/cross moments, not the draft recursion."""
    means = {j: F(2, j * (j - 1)) for j in range(2, n + 1)}
    time_means = {i: sum(means[j] for j in range(i, n + 1))
                  for i in range(2, n + 1)}
    cross = {(i, j): time_means[i] * time_means[j] +
             sum(means[r] ** 2 for r in range(max(i, j), n + 1))
             for i, j in product(range(2, n + 1), repeat=2)}
    m = n - 1
    total = sum(time_means.values())
    total_sq = sum(cross.values())
    square_sum = sum(cross[i, i] for i in range(2, n + 1))
    a = total / m
    b = sum(value for (i, j), value in cross.items() if i != j) / (m * (m - 1))
    return total, total_sq, square_sum, a, b, b - a * a


def main():
    s, u, q, a, b = F(1), F(2), F(2), F(1), F(1)
    for n in range(3, 61):
        k, m = n - 3, n - 1
        e = F(2, n * m)
        old_a, old_b = a, b
        a = e + F(m - 1, m) * old_a
        b = 2 * e * e + 2 * e * F(m - 1, m) * old_a + F(m - 2, m) * old_b
        s, u, q = s + m * e, u + 2 * m * e * s + 2 * m * m * e * e, q + 2 * e * s + 2 * m * e * e
        expected = direct_moments(n)
        assert expected[:5] == (s, u, q, a, b), (n, expected, (s, u, q, a, b))
        c = b - a * a
        assert c == F(k, k + 2) * (old_b - old_a ** 2) + e ** 2 - old_a ** 2 / (k + 2) ** 2
        assert c < 0
        assert a >= F(2, n)
        assert e < old_a / (n - 1)
        assert s == (n - 1) * a
        assert u - q == (n - 1) * (n - 2) * b
        if n == 3:
            assert c == -F(5, 36)
        if n in (3, 4, 5, 10, 60):
            print(f'n={n}: mean={a}, covariance={c}')
    # A rational exhaustive check of the deterministic list identity, independent of moments.
    lists = [[], [F(0)], [F(2, 3)], [F(-1), F(2), F(5, 7)]]
    for xs, z in product(lists, (F(-2), F(0), F(1, 3), F(4))):
        ys = [z] + [x + z for x in xs]
        assert sum(ys) == sum(xs) + (len(xs) + 1) * z
        assert sum(y*y for y in ys) == sum(x*x for x in xs) + 2*z*sum(xs) + (len(xs)+1)*z*z
        assert sum(ys)**2 - sum(y*y for y in ys) == sum(x*y for i,x in enumerate(ys) for j,y in enumerate(ys) if i != j)
    # These are algebraic identities checked independently by SymPy when available.
    try:
        import sympy as sp
    except ImportError:
        print('SymPy unavailable: exact finite checks passed; symbolic identity checks skipped.')
    else:
        x, aa, bb = sp.symbols('x aa bb')
        e = 2/((x+2)*(x+3))
        ap = e+(x+1)/(x+2)*aa
        bp = 2*e**2+2*e*(x+1)/(x+2)*aa+x/(x+2)*bb
        assert sp.factor(bp-ap**2-(x/(x+2)*(bb-aa**2)+e**2-aa**2/(x+2)**2)) == 0
        assert sp.factor(e+(x+1)/(x+2)*(2/(x+2))-2/(x+3)-2*(x+1)/((x+2)**2*(x+3))) == 0
        assert sp.factor((2/(x+2))/(x+2)-e-2/((x+2)**2*(x+3))) == 0
        print('Symbolic covariance recursion and both induction identities: exact.')
    print('PASS: direct independent exponential-gap moments for n=3,...,60; list identities; sharp three-tip value.')


if __name__ == '__main__':
    main()
