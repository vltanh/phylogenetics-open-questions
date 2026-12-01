#!/usr/bin/env python3
"""Independent finite checks. Uses exact rationals and 80-digit Decimal; never calls Lean."""
from decimal import Decimal, getcontext
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
import json
import random

getcontext().prec = 80
TOL = Decimal('1e-65')
RNG = random.Random(201501001)


def dec(x):
    x = F(x)
    return Decimal(x.numerator) / Decimal(x.denominator)


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(row) for row in zip(*a)]


def mul(a, b):
    return [[sum((a[i][k] * b[k][j] for k in range(len(b))), F(0))
             for j in range(len(b[0]))] for i in range(len(a))]


def scale(a, c):
    return [[c * x for x in row] for row in a]


def tr(a):
    return sum((a[i][i] for i in range(len(a))), F(0))


def det(a):
    if len(a) == 1:
        return a[0][0]
    return sum(((-1) ** j * a[0][j] * det([row[:j] + row[j + 1:] for row in a[1:]])
                for j in range(len(a))), F(0))


def inv(a):
    n = len(a)
    b = [row[:] + unit for row, unit in zip(a, eye(n))]
    for i in range(n):
        pivot = next(j for j in range(i, n) if b[j][i])
        b[i], b[pivot] = b[pivot], b[i]
        q = b[i][i]
        b[i] = [x / q for x in b[i]]
        for j in range(n):
            if j != i:
                q = b[j][i]
                b[j] = [x - q * y for x, y in zip(b[j], b[i])]
    return [row[n:] for row in b]


def quad(a, v):
    return sum((v[i] * a[i][j] * v[j] for i in range(len(v)) for j in range(len(v))), F(0))


def spd(n):
    l = [[F(RNG.randint(-2, 2)) if j < i else
          F(RNG.randint(1, 3)) if j == i else F(0) for j in range(n)] for i in range(n)]
    return mul(l, transpose(l))


def gap(x):
    return x - 1 - x.ln()


def loss(s, m, c, u):
    v = [x - y for x, y in zip(m, u)]
    ci = inv(c)
    return dec(det(c)).ln() + dec(tr(mul(s, ci))) + dec(quad(ci, v))


def scalar_checks():
    count = 0
    for q in [F(k, 100) for k in range(1, 1001)] + [F(1, 10 ** k) for k in range(1, 31)] + [F(10 ** k) for k in range(1, 16)]:
        x = dec(q)
        h = gap(x)
        assert h >= -TOL
        assert (x.sqrt() - 1) ** 2 <= h + TOL
        for increment in (Decimal(0), Decimal('0.25'), Decimal(3)):
            d = max(h, Decimal(0)) + increment
            assert abs(x.sqrt() - 1) <= d.sqrt() + TOL
            assert abs(x - 1) <= d.sqrt() * (2 + d.sqrt()) + TOL
            assert (-d - 1).exp() <= x + TOL
            assert x <= 2 * (d + Decimal(2).ln()) + TOL
            if d < 1:
                assert (1 - d.sqrt()) ** 2 <= x + TOL
                assert x <= (1 + d.sqrt()) ** 2 + TOL
            count += 1
    assert gap(Decimal(1)) == 0
    return count


def matrix_checks():
    algebra = mean = certificate = 0
    for n in (2, 3):
        for _ in range(120):
            # W is SPD, so W is the actual positive square root of S = W^2.
            w, c = spd(n), spd(n)
            s = mul(w, w)
            b = mul(mul(w, inv(c)), w)
            assert tr(b) == tr(mul(s, inv(c)))
            assert det(b) == det(s) / det(c) > 0
            assert mul(mul(w, inv(b)), w) == c
            algebra += 1
            v = [F(RNG.randint(-4, 4), 3) for _ in range(n)]
            q = quad(inv(c), v)
            assert q >= 0
            for i in range(n):
                assert v[i] ** 2 <= c[i][i] * q
                mean += 1
            if n != 2:
                continue
            # Exact 2x2 characteristic roots, evaluated at 80-digit precision.
            trace, determinant = dec(tr(b)), dec(det(b))
            disc = (trace * trace - 4 * determinant).sqrt()
            eigenvalues = ((trace - disc) / 2, (trace + disc) / 2)
            m = [F(0), F(0)]
            u = v
            reference, reference_mean = scale(s, F(10)), [F(4), F(-3)]
            eta = Decimal('0.05')
            fitted = loss(s, m, c, u)
            ref = loss(s, m, reference, reference_mean)
            excess = fitted - dec(det(s)).ln() - n
            assert abs(excess - sum(gap(x) for x in eigenvalues) - dec(q)) < TOL
            if fitted > ref + eta:
                continue
            d = ref - dec(det(s)).ln() - n + eta
            assert d >= 0
            assert dec(q) <= d + TOL
            radius = d.sqrt() * (2 + d.sqrt())
            for x in eigenvalues:
                assert x > 0
                assert abs(x - 1) <= radius + TOL
                assert (-d - 1).exp() <= x + TOL
                assert x <= 2 * (d + Decimal(2).ln()) + TOL
            for i in range(n):
                for j in range(n):
                    assert abs(dec(b[i][j] - F(i == j))) <= n * radius + TOL
            certificate += 1
    assert certificate > 0
    return algebra, mean, certificate


@lru_cache(None)
def trees(leaves):
    if len(leaves) == 1:
        return (leaves[0],)
    out = []
    first, rest = leaves[0], leaves[1:]
    for size in range(len(rest)):
        for subset in combinations(rest, size):
            left = tuple(sorted((first,) + subset))
            right = tuple(x for x in leaves if x not in left)
            out.extend((a, b) for a in trees(left) for b in trees(right))
    return tuple(out)


def clades(tree):
    if isinstance(tree, int):
        return [frozenset((tree,))]
    left, right = clades(tree[0]), clades(tree[1])
    return left + right + [left[-1] | right[-1]]


def tree_checks():
    models = pairs = 0
    expected = {2: 1, 3: 3, 4: 15, 5: 105}
    for n in expected:
        topologies = trees(tuple(range(n)))
        assert len(topologies) == expected[n]
        for tree in topologies:
            features = clades(tree)
            for trial in range(3):
                weight = [F((e + trial) % 7, 5) for e in range(len(features))]
                c = [[sum((w for w, cl in zip(weight, features) if i in cl and j in cl), F(0))
                      for j in range(n)] for i in range(n)]
                assert tr(c) == sum((w * len(cl) for w, cl in zip(weight, features)), F(0))
                assert all(0 <= w <= tr(c) for w in weight)
                v = [F((-1) ** i * (i + 1), 3) for i in range(n)]
                assert quad(c, v) == sum((w * sum((v[i] for i in cl), F(0)) ** 2
                                         for w, cl in zip(weight, features)), F(0)) >= 0
                for i in range(n):
                    root_i = sum((w for w, cl in zip(weight, features) if i in cl), F(0))
                    assert root_i == c[i][i]
                    for j in range(n):
                        path = sum((w for w, cl in zip(weight, features) if (i in cl) != (j in cl)), F(0))
                        assert path == c[i][i] + c[j][j] - 2 * c[i][j]
                        assert (c[i][i] + c[j][j] - path) / 2 == c[i][j]
                        pairs += 1
                models += 1
    return models, pairs


def main():
    scalar = scalar_checks()
    matrix, mean, certificate = matrix_checks()
    models, pairs = tree_checks()
    print(json.dumps(dict(status='PASS', decimal_precision=80,
        scalar_barrier_cases=scalar, rational_matrix_identities=matrix,
        rational_mean_coordinate_bounds=mean, noncommuting_spectral_certificates=certificate,
        brownian_tree_models=models, root_augmented_distance_pairs=pairs), indent=2))


if __name__ == '__main__':
    main()
