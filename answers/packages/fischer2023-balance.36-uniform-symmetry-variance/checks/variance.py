"""Exact shape coefficients, an independent labelled-tree check and a slope enclosure."""
from collections import Counter
from fractions import Fraction
from math import comb, prod


def shape_polynomials(limit):
    """P_n(u) from the unordered-pair recurrence, using integer coefficients."""
    polynomials = [[], [1]]
    for n in range(2, limit + 1):
        twice = [0] * n
        for i in range(1, n):
            for a, left in enumerate(polynomials[i]):
                if left:
                    for b, right in enumerate(polynomials[n - i]):
                        twice[a + b] += left * right
        if n % 2 == 0:
            for a, count in enumerate(polynomials[n // 2]):
                twice[2 * a] -= count
                twice[2 * a + 1] += 2 * count
        assert all(c >= 0 and c % 2 == 0 for c in twice)
        polynomials.append([c // 2 for c in twice])
    return polynomials


def labelled_check(polynomials, limit):
    """Separate root splits according to the clade containing label 1."""
    shapes = [None, {(): 1}]
    for n in range(2, limit + 1):
        counts = Counter()
        for i in range(1, n):
            choices = comb(n - 1, i - 1)
            for a, x in shapes[i].items():
                for b, y in shapes[n - i].items():
                    counts[tuple(sorted((a, b)))] += choices * x * y
        shapes.append(counts)
    def symmetry(tree):
        return 0 if not tree else symmetry(tree[0]) + symmetry(tree[1]) + (tree[0] == tree[1])
    for n in range(1, limit + 1):
        observed = Counter()
        for tree, count in shapes[n].items():
            observed[symmetry(tree)] += count
        nfac = prod(range(1, n + 1))
        assert all(observed[k] * (1 << k) == c * nfac for k, c in enumerate(polynomials[n]))
        assert sum(observed.values()) == prod(range(1, 2 * n - 2, 2))


def slope_bounds(polynomials):
    nmax = len(polynomials) - 1
    h = z = u = Fraction(0)
    for n, coeffs in enumerate(polynomials[1:], start=1):
        for k, c in enumerate(coeffs):
            term = Fraction(c, 4 ** (n + k))
            h += term
            z += 4 * n * term
            u += 4 * k * term
    tail = Fraction(1, 2 ** (nmax + 1))
    dtail = Fraction(2 * (nmax + 2), 2 ** nmax)
    # All three partial sums and their tails are nonnegative.
    low = h + h**2 + u - (h + tail) * (z + dtail)
    high = (h + tail) + (h + tail)**2 + u + dtail - h * z
    return low, high


def moments(p):
    weights = [Fraction(c, 1 << k) for k, c in enumerate(p)]
    mass = sum(weights)
    mean = sum(k * w for k, w in enumerate(weights)) / mass
    return mean, sum((k - mean)**2 * w for k, w in enumerate(weights)) / mass


if __name__ == "__main__":
    polys = shape_polynomials(48)
    labelled_check(polys, 12)
    assert moments(polys[4]) == (Fraction(7, 5), Fraction(16, 25))
    assert moments(polys[5]) == (Fraction(11, 7), Fraction(26, 49))
    low, high = slope_bounds(polys)
    print("Rational enclosure (decimal endpoints rounded for display)", float(low), float(high))
    print("Exact n=48 variance", moments(polys[48])[1])
    assert 10**13 * low > 1049440415313 and 10**13 * high < 1049440415319
