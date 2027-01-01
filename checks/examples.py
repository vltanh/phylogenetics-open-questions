"""Check the quartet comparisons on finite examples. Run with Python 3.11 or later."""

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import cosh, exp, isclose, prod


def check_generator():
    """Check the integer eigenbasis, fourth moments and every possible lumping."""
    states = range(4)
    pi = (1, 2, 3, 4)
    q = ((-90, 14, 12, 64), (7, -65, 54, 4),
         (4, 36, -64, 24), (16, 2, 18, -36))
    modes = ((1, 1, 1, 1), (3, -5, -3, 4), (6, -5, 4, -2), (-6, -2, 2, 1))
    rates = (0, 40, 115, 100)
    for i in states:
        assert sum(q[i]) == 0
        for j in states:
            assert i == j or q[i][j] > 0
            assert pi[i] * q[i][j] == pi[j] * q[j][i]
        for f, k in zip(modes, rates):
            assert sum(q[i][j] * f[j] for j in states) == -k * f[i]
    for i, j in combinations(states, 2):
        assert sum(pi[z] * modes[i][z] * modes[j][z] for z in states) == 0
        for size in (1, 2):
            for block in combinations(set(states) - {i, j}, size):
                assert sum(q[i][j1] - q[j][j1] for j1 in block) != 0

    def numerator(m):
        return sum(pi[z] * prod(modes[t][z] for t in m) for z in states)

    assert [numerator(m) for m in combinations_with_replacement((1, 2, 3), 4)] == [
        2598, 576, 432, 2262, 264, 696, 1194, -372, 672, -624, 3378, -444,
        1704, -1128, 1380]
    # Independent finite example of the separation step near a constant rate.
    v = [F(100001, 100000) ** i for i in states]
    slopes = [sum(v[i] * rates[t] for i, t in enumerate(m)) for m in product(states, repeat=4)]
    assert len(set(slopes)) == len(slopes)
    # Check the random walk transform with repeated endpoints.
    eta = F(1, 1000)
    for level in range(8):
        speeds = [1 + eta * sum(bits) for bits in product((-1, 1), repeat=level)]
        assert min(speeds) > F(99, 100) and max(speeds) < F(101, 100)
        assert sum(speeds) == len(speeds)
        for beta in (0, 0.1, 1, 20):
            lhs = sum(exp(-beta * g) for g in speeds) / len(speeds)
            assert isclose(lhs, exp(-beta) * cosh(beta * eta) ** level, rel_tol=2e-14)


SPLITS = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))


def check_patterns():
    """Sum over internal states and observed patterns for a nonuniform equal-input model."""
    states = range(3)
    pi = (F(1, 6), F(1, 3), F(1, 2))
    f, g = (2, -1, 0), (3, 0, -1)
    tips = (F(1, 3), F(4, 5), F(1, 17), F(9, 10))  # exp(-s)
    patterns = list(product(states, repeat=4))

    def p(decay, i, j):
        return pi[j] * (1 - decay) + (i == j) * decay

    for inner in (F(1), F(7, 8), F(1, 101)):
        law = {}
        for z in patterns:
            law[z] = sum(pi[i] * p(inner, i, j) * prod(
                p(tips[t], i if t < 2 else j, z[t]) for t in range(4))
                for i, j in product(states, repeat=2))
        assert sum(law.values()) == 1
        means = []
        for a, b, c, d in SPLITS:
            same = sum(law[z] * (f[z[a]] * f[z[b]] * g[z[c]] * g[z[d]] +
                                  g[z[a]] * g[z[b]] * f[z[c]] * f[z[d]]) for z in patterns)
            means.append(same)
            for i, j, k, ell in ((a, b, c, d), (a, b, d, c), (c, d, a, b), (c, d, b, a)):
                total = sum(law[u] * law[w] / (pi[u[i]] * pi[u[j]])
                            for u in patterns for w in patterns if u[i] == w[k] and u[j] == w[ell])
                assert total == 1 + 2 * prod(tips) * (1 if b == 1 else inner**2)
        gap = prod(tips) * sum(pi[i] * p(inner, i, j) * (f[i] * g[j] - f[j] * g[i])**2
                               for i, j in product(states, repeat=2))
        assert means[0] - means[1] == gap and means[1] == means[2]
        assert (gap > 0) == (inner < 1)


def check_outgroups():
    """Check the four-outgroup elimination on positive values, including coincidences."""
    for a, b, c, d in product(range(1, 5), repeat=4):
        rows = ((b, c, d), (a, d, c), (d, a, b), (c, b, a))
        for u, v, w in product(range(-2, 3), repeat=3):
            if b == c and u != v or b == d and u != w or c == d and v != w:
                continue
            if all(i*u + j*v + k*w == 0 for i, j, k in rows):
                assert u == v == w == 0


def check_fitted():
    """Compute the trace by independent mode sums for each choice of reference."""
    tips = (0.2, 1.3, 0.2, 1.3)
    ancestor = 0.7
    for speeds, order in (((1.0,), (0, 1, 2)), ((0.5, 1.5), (1, 0, 2))):
        for reference in range(4):
            values = [0.0] * 3
            for k in (0, 0.40, 1.15, 1.00):
                corr = {}
                for x, y in permutations(range(4), 2):
                    d = 0 if x // 2 == y // 2 else 0.001
                    corr[x, y] = sum(exp(-k*g*(tips[x]+tips[y]+2*ancestor*d)) /
                                     (1+2*k*g*ancestor) for g in speeds) / len(speeds)
                if k > 0 and reference == 0:
                    # Invert the same conditional eigenvalues with the speed law supplied.
                    distances = {}
                    for pair, observed in corr.items():
                        lo, hi = 0.0, 4.0
                        for _ in range(56):
                            mid = (lo + hi) / 2
                            value = sum(exp(-k*g*mid) / (1+2*k*g*ancestor)
                                        for g in speeds) / len(speeds)
                            if value > observed:
                                lo = mid
                            else:
                                hi = mid
                        distances[pair] = (lo + hi) / 2
                    sums = [distances[a, b] + distances[c, d] for a, b, c, d in SPLITS]
                    assert sums[0] < min(sums[1:])
                    assert isclose(sums[1], sums[2], abs_tol=1e-12)
                    assert isclose(sums[1]-sums[0], 4*ancestor*0.001, abs_tol=1e-12)
                for j, (a, b, c, d) in enumerate(SPLITS):
                    for x, y in ((a, b), (c, d)):
                        if reference not in (x, y):
                            values[j] += corr[x, y] / (corr[x, reference] * corr[y, reference])
            i, j, k = order
            assert values[i] > values[j] + 1e-5
            if len(speeds) == 1:
                assert isclose(values[j], values[k], rel_tol=2e-14)
            else:
                assert values[j] > values[k] + 1e-5


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization so assertions are active.")
    check_generator()
    check_patterns()
    check_outgroups()
    check_fitted()
    print("Generator, moment, site, pair, outgroup and reference checks passed.")
