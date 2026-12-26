#!/usr/bin/env python3
"""Independent exact checks; no external Python dependencies required."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import factorial, prod


def counts(n):
    for a in range(n + 1):
        for b in range(n - a + 1):
            for c in range(n - a - b + 1):
                for d in range(n - a - b - c + 1):
                    yield a, b, c, d, n - a - b - c - d


def summary(x):
    a, b, c, d, e = x
    return sum(x), b + c + e, b + d + e, c + d + e


def fibre(s):
    n, d12, d13, d23 = s
    for a in range(n + 1):
        x = (a, n - d23 - a, n - d13 - a, n - d12 - a,
             d12 + d13 + d23 + 2 * a - 2 * n)
        if min(x) >= 0 and summary(x) == s:
            yield x


def coeff(x):
    out = factorial(sum(x))
    denominator = 1
    for xi in x:
        denominator *= factorial(xi)
    assert out % denominator == 0
    return out // denominator


def probability(p, x):
    v = F(coeff(x))
    for pi, xi in zip(p, x):
        v *= pi ** xi
    return v


def odds(p):
    a, b, c, d, e = p
    return a * e * e / (b * c * d)


def star_formula(k, t):
    a = (1 + 3 * (k - 1) * t**2 + (k - 1) * (k - 2) * t**3) / k**2
    b = (k - 1) * (1 - t) * (1 + t + (k - 2) * t**2) / k**2
    e = (k - 1) * (k - 2) * (1 - t)**2 * (1 + 2 * t) / k**2
    return a, b, b, b, e


def category(i, j, k):
    if i == j == k:
        return 0
    if j == k:
        return 1
    if i == k:
        return 2
    if i == j:
        return 3
    return 4


def star_by_pruning(k, t):
    p = [F(0)] * 5
    def transition(r, x):
        return (1 + (k - 1) * t) / k if r == x else (1 - t) / k
    for r, a, b, c in product(range(k), repeat=4):
        p[category(a, b, c)] += F(1, k) * transition(r, a) * transition(r, b) * transition(r, c)
    return tuple(p)


def verify_boundary_supports():
    """Direct enumeration of cross-products, independent of the fibre normal form."""
    models = list(product((0, 1), repeat=5)) + [
        (1, 2, 1, 1, 1), (2, 1, 1, 1, 1), (1, 1, 2, 2, 2),
        (0, 1, 2, 3, 0), (2, 0, 0, 0, 3),
    ]
    checked = 0
    for n in range(11):
        groups = defaultdict(list)
        for x in counts(n):
            groups[summary(x)].append(x)
        groups = [xs for xs in groups.values() if len(xs) > 1]
        values = {
            p: [[prod(pi**xi for pi, xi in zip(p, x)) for x in xs] for xs in groups]
            for p in models
        }
        for p, q in product(models, repeat=2):
            a, b, c, d, e = p
            A, B, C, D, E = q
            expected = (
                n < 3 or b*c*d*A*E**2 == B*C*D*a*e**2 or
                (n % 3 != 0 and all(pi*qi == 0 for pi, qi in zip(p, q)))
            )
            actual = all(
                all(u*t == v*s for u, v in zip(vp, vq))
                for vp, vq in zip(values[p], values[q])
                for s, t in zip(vp, vq)
            )
            assert actual == expected, (n, p, q)
            checked += 1
    return checked


def verify():
    checked = 0
    for n in range(21):
        groups = defaultdict(list)
        for x in counts(n):
            groups[summary(x)].append(x)
            checked += 1
        assert max(map(len, groups.values())) == n // 3 + 1
        for s, xs in groups.items():
            assert set(xs) == set(fibre(s))
            assert len({x[0] for x in xs}) == len(xs)
            for a, b, c, d, e in xs:
                down = min(a, e // 2)
                up = min(b, c, d)
                assert len(xs) == down + up + 1
                assert {x[0] for x in xs} == set(range(a - down, a + up + 1))
                assert (len(xs) == 1) == ((b == 0 or c == 0 or d == 0) and (a == 0 or e < 2))
            if n < 3:
                assert len(xs) == 1
            binary = [x for x in xs if x[4] == 0]
            assert len(binary) <= 1
        if n <= 8:
            for d12, d13, d23 in product(range(n + 2), repeat=3):
                s = (n, d12, d13, d23)
                dmax = max(d12, d13, d23)
                lo = max(0, n - (d12 + d13 + d23) // 2)
                hi = max(0, n - dmax)
                feasible = dmax <= n and lo <= hi
                assert feasible == (s in groups)
                direct = set()
                if dmax <= n:
                    direct = {
                        (a, n - d23 - a, n - d13 - a, n - d12 - a,
                         d12 + d13 + d23 + 2*a - 2*n)
                        for a in range(lo, hi + 1)
                    }
                assert direct == set(groups.get(s, []))
    for k in range(2, 9):
        for t in [F(1, 4), F(1, 3), F(1, 2), F(2, 3)]:
            assert star_formula(k, t) == star_by_pruning(k, t)
            assert sum(star_formula(k, t)) == 1
    p = (F(1, 15), F(2, 15), F(3, 15), F(4, 15), F(5, 15))
    dp = (F(1, 20), F(-1, 20), F(1, 10), F(0), F(-1, 10))
    assert sum(dp) == 0
    kappa = dp[0] / p[0] - dp[1] / p[1] - dp[2] / p[2] - dp[3] / p[3] + 2 * dp[4] / p[4]
    for n in range(9):
        groups = defaultdict(list)
        for x in counts(n):
            groups[summary(x)].append(x)
        full_info = F(0)
        compressed_info = F(0)
        scalar_loss = F(0)
        total_mass = F(0)
        for xs in groups.values():
            masses = [probability(p, x) for x in xs]
            z = sum(masses)
            total_mass += z
            a0 = min(x[0] for x in xs)
            weights = [F(coeff(x)) * odds(p)**(x[0] - a0) for x in xs]
            assert [m / z for m in masses] == [w / sum(weights) for w in weights]
            scores = [sum(F(xi) * dpi / pi for xi, dpi, pi in zip(x, dp, p)) for x in xs]
            full_info += sum(m * score**2 for m, score in zip(masses, scores))
            compressed_info += sum(m * score for m, score in zip(masses, scores))**2 / z
            mean_a = sum(m * x[0] for m, x in zip(masses, xs)) / z
            scalar_loss += sum(m * (x[0] - mean_a)**2 for m, x in zip(masses, xs))
        assert total_mass == 1
        assert full_info - compressed_info == scalar_loss * kappa**2
        assert (scalar_loss == 0) == (n < 3)
    assert odds(star_formula(4, F(1, 3))) == F(500, 343)
    assert odds(star_formula(4, F(1, 2))) == F(4, 3)
    boundary_checked = verify_boundary_supports()
    print(f'PASS: {checked} exact count vectors; all fibres through n=20;')
    print('independent rooted-state pruning for 2..8 states; exact conditional law;')
    print('finite-sample Fisher loss identity through n=8; distinct JC odds.')
    print(f'{boundary_checked} fixed-length boundary-model pairs, all supports, n=0..10.')
    print('3024 arbitrary summaries checked for direct enumeration, including infeasible data.')


if __name__ == '__main__':
    verify()
