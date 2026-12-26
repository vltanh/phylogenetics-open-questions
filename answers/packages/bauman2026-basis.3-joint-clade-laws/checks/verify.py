"""Exact tree profile laws and independent checks of the pole calculation."""

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product
from math import comb, factorial
import json


def histogram(sizes, n):
    """Profile counts of ordered leaf-splitting histories, totaling (n-1)!."""
    if not 1 <= n or any(k < 2 for k in sizes) or len(set(sizes)) != len(sizes):
        raise ValueError('use a positive leaf count and distinct clade sizes at least two')
    laws = [None, Counter({(0,) * len(sizes): 1})]
    for m in range(2, n + 1):
        current = Counter()
        root = tuple(int(k == m) for k in sizes)
        for k in range(1, m):
            interleavings = comb(m - 2, k - 1)
            for a, h in laws[k].items():
                for b, j in laws[m - k].items():
                    profile = tuple(x + y + z for x, y, z in zip(a, b, root))
                    current[profile] += h * j * interleavings
        assert current.total() == factorial(m - 1)
        laws.append(current)
    return laws


def grow_separately(sizes, n):
    """Split each leaf explicitly, independent of the recursive convolution."""
    alphabet = {'L': 0, 'I': 1}
    shapes = Counter({'L': 1})
    for _ in range(1, n):
        result = Counter()
        for tree, multiplicity in shapes.items():
            for i, node in enumerate(tree):
                if node == 'L':
                    result[tree[:i] + 'ILL' + tree[i + 1:]] += multiplicity
        shapes = result
    profiles = Counter()
    for tree, multiplicity in shapes.items():
        pending = []
        fringe = Counter()
        for v in reversed(tree):
            if not alphabet[v]:
                pending.append(1)
            else:
                n_leaves = pending.pop() + pending.pop()
                pending.append(n_leaves)
                fringe[n_leaves] += 1
        assert pending == [n]
        profiles[tuple(fringe[k] for k in sizes)] += multiplicity
    return profiles


def pgf_initial(weights, n):
    """Exact or decimal evaluation of the PGFs for input weights by size."""
    one = next(iter(weights.values())) ** 0
    values = [one - one, one]
    for m in range(2, n + 1):
        values.append(weights.get(m, one) * sum(values[k] * values[m - k]
                                               for k in range(1, m)) / (m - 1))
    return values


def correction(weights):
    initial = pgf_initial(weights, max(weights))
    poly = [0] * (max(weights) - 1)
    for m, weight in weights.items():
        poly[m - 2] = (weight - 1) * sum(initial[k] * initial[m - k] for k in range(1, m))
    return poly


def ode_coefficients(poly, degree, unit):
    output = [unit, -unit]
    for j in range(degree - 1):
        output.append(-sum(poly[i] * output[j - i] for i in range(min(j + 1, len(poly)))) /
                      ((j + 1) * (j + 2)))
    return output


def mul(a, b):
    result = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return result


def add(*polynomials):
    result = [F(0)] * max(map(len, polynomials))
    for poly in polynomials:
        for j, coefficient in enumerate(poly):
            result[j] += coefficient
    return result


def integrate_twice_negative(a):
    return [F(0), F(0)] + [-x / ((j + 1) * (j + 2)) for j, x in enumerate(a)]


def mean_rate(m):
    return F(2, m * (m + 1))


def z_derivative(m):
    return [F(0)] * (m - 2) + [F(m - 1)]


def covariance_rate(m, k):
    """Differentiate the initial-value ODE and the unique pole equation exactly."""
    base = [F(1), F(-1)]
    a, b = z_derivative(m), z_derivative(k)
    u_a, u_b = [integrate_twice_negative(mul(poly, base)) for poly in (a, b)]
    largest = max(m, k)
    r_ab = z_derivative(m) if m == k else [F(0)] * (largest - 2) + [
        (largest - 1) * largest * mean_rate(min(m, k))]
    u_ab = integrate_twice_negative(add(mul(r_ab, base), mul(a, u_b), mul(b, u_a)))
    rho_a, rho_b = sum(u_a), sum(u_b)
    rho_ab = (sum(u_ab) + sum(i * x for i, x in enumerate(u_a)) * rho_b +
              sum(j * x for j, x in enumerate(u_b)) * rho_a)
    return rho_a * rho_b - rho_ab


def exact_moments(law, n):
    size = len(next(iter(law)))
    total = factorial(n - 1)
    numbers = [F(sum(key[i] * weight for key, weight in law.items()), total) for i in range(size)]
    covariance = [[F(sum(key[i] * key[j] * weight for key, weight in law.items()), total) -
                   numbers[i] * numbers[j] for j in range(size)] for i in range(size)]
    return numbers, covariance


def evaluate(poly, x):
    result = 0
    for coefficient in reversed(poly):
        result = coefficient + x * result
    return result


def cumulant(sizes, theta):
    polynomial = correction({k: x.exp() for k, x in zip(sizes, theta)})
    u = ode_coefficients(polynomial, 70, Decimal(1))
    du = [i * val for i, val in enumerate(u)][1:]
    pole = Decimal(1)
    for _ in range(16):
        delta = evaluate(u, pole) / evaluate(du, pole)
        pole -= delta
        if abs(delta) < Decimal('1e-49'):
            break
    return -pole.ln()


def changes(sizes, theta):
    d = Decimal('1e-13')
    origin = cumulant(sizes, theta)
    d1 = [Decimal(0)] * len(theta)
    d2 = [[Decimal(0) for _ in theta] for _ in theta]

    def shifted(first, sign, second=None, sign2=0):
        other = theta.copy()
        other[first] += sign * d
        if second is not None:
            other[second] += sign2 * d
        return cumulant(sizes, other)

    for i in range(len(theta)):
        plus, minus = shifted(i, 1), shifted(i, -1)
        d1[i] = (plus - minus) / (2 * d)
        d2[i][i] = (plus + minus - 2 * origin) / (d * d)
        for j in range(i):
            d2[i][j] = d2[j][i] = (shifted(i, 1, j, 1) - shifted(i, 1, j, -1) -
                                   shifted(i, -1, j, 1) + shifted(i, -1, j, -1)) / (4 * d * d)
    return origin, d1, d2


def saddlepoint(sizes, n, profile):
    with localcontext() as c:
        c.prec = 60
        theta = [Decimal(0)] * 2
        target = [Decimal(x) / n for x in profile]
        for _ in range(20):
            value, gradient, h = changes(sizes, theta)
            a, b, d = h[0][0], h[0][1], h[1][1]
            det = a * d - b * b
            u, v = [want - actual for want, actual in zip(target, gradient)]
            if abs(u) + abs(v) < Decimal('1e-23'):
                break
            theta[0] += (d * u - b * v) / det
            theta[1] += (a * v - b * u) / det
        else:
            raise ValueError('saddlepoint iteration did not converge')
        dot = sum(a * b for a, b in zip(theta, target))
        return (-n * (dot - value)).exp() / (2 * Decimal('3.1415926535897932384626433832795') * n * det.sqrt())


def third_cumulant(law, n, coords):
    avg = [F(sum(v[i] * mass for v, mass in law.items()), factorial(n - 1)) for i in coords]
    result = F(0)
    for profile, mass in law.items():
        factors = [profile[i] - mean for i, mean in zip(coords, avg)]
        result += mass * factors[0] * factors[1] * factors[2]
    return result / factorial(n - 1)


def verify():
    exact_cases = cumulant_cases = ode_cases = 0
    for sizes in ((2,), (4,), (2, 3), (3, 5), (2, 4, 7), (3, 4, 5)):
        prepared = histogram(sizes, 25)
        for n in range(2, 9):
            assert prepared[n] == grow_separately(sizes, n)
            exact_cases += 1
        weights = {m: F(2 * j + 3, j + 3) for j, m in enumerate(sizes, 1)}
        p = pgf_initial(weights, 24)
        u = ode_coefficients(correction(weights), 24, F(1))
        for j in range(24):
            assert sum(u[i] * p[j - i + 1] for i in range(j + 1)) == -(j + 1) * u[j + 1]
            ode_cases += 1
        for n in range(max(sizes) + 1, 26):
            means, cov = exact_moments(prepared[n], n)
            assert means == [n * mean_rate(m) for m in sizes]
            for i, a in enumerate(sizes):
                for j, b in enumerate(sizes):
                    if n > a + b:
                        assert cov[i][j] == n * covariance_rate(a, b)
                        cumulant_cases += 1
        for coords in product(range(len(sizes)), repeat=3):
            n = sum(sizes[i] for i in coords) + 1
            assert n < 25
            assert third_cumulant(prepared[n], n, coords) / n == third_cumulant(
                prepared[n + 1], n + 1, coords) / (n + 1)
            cumulant_cases += 1
    sizes = (4, 5)
    check = histogram(sizes, 84)
    numerical = []
    for n in (36, 60, 84):
        counts = tuple(round(n * mean_rate(k)) for k in sizes)
        target = Decimal(check[n][counts]) / factorial(n - 1)
        approx = saddlepoint(sizes, n, counts)
        numerical.append({'leaves': n, 'profile': counts, 'exact_probability': float(target),
                          'saddlepoint_approximation': float(approx),
                          'signed_relative_error': float((approx - target) / target)})
    return {'grow_tree_histogram_comparisons': exact_cases, 'formal_series_coefficient_checks': ode_cases,
            'mean_covariance_and_third_cumulant_checks': cumulant_cases,
            'saddlepoint_examples': numerical,
            'covariance_for_sizes_4_5': [[str(covariance_rate(a, b)) for b in sizes] for a in sizes]}


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2, sort_keys=True))
