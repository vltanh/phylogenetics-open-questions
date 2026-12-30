"""Exact calculations with finite competing rates and switching triplets."""
from fractions import Fraction as F
from math import isqrt, prod

from discordance import law, probability, rational


def solve(matrix, rhs):
    """Solve a nonsingular square system by exact row elimination."""
    n = len(rhs)
    if not n or len(matrix) != n or any(len(row) != n for row in matrix):
        raise ValueError("expected a nonempty square system")
    rows = [list(map(rational, row)) + [rational(y)] for row, y in zip(matrix, rhs)]
    for i in range(n):
        j = next((j for j in range(i, n) if rows[j][i]), None)
        if j is None:
            raise ValueError("singular system")
        rows[j], rows[i] = rows[i], rows[j]
        pivot = [x / rows[i][i] for x in rows[i]]
        rows[i] = pivot
        for k in range(n):
            if i != k and rows[k][i]:
                rows[k] = [x - rows[k][i] * z for x, z in zip(rows[k], pivot)]
    return tuple(row[-1] for row in rows)


def clock(rates, initial, terminal, s):
    """Return the observed law for a positive stopping rate."""
    s = rational(s)
    p = law(initial)
    n = len(p)
    rows = [tuple(map(rational, row)) for row in rates]
    calls = [law(row) for row in terminal]
    if (s <= 0 or len(rows) != n or len(calls) != n or
            any(len(row) != n or min(row) < 0 for row in rows) or
            len(set(map(len, calls))) != 1):
        raise ValueError("invalid rates or incompatible state and call spaces")
    matrix = [[(s + sum(row) if i == j else 0) - a
               for j, a in enumerate(row)] for i, row in enumerate(rows)]
    columns = [solve(matrix, [s * x for x in col]) for col in zip(*calls)]
    return law(sum(x * y for x, y in zip(p, col)) for col in columns)


def calibration(u, v):
    """Sharp interval of orthology mistakes for given offset and contrast."""
    u, v = probability(u), probability(v)
    lo, hi = max(F(0), 1 - 3*u, (3*u - 1)/2), 1-v
    if lo > hi:
        raise ValueError("incompatible call probabilities")
    return lo, hi


def triplet(theta, s):
    """Concordance under repeated switching, coalescence and clock stopping."""
    c, a, b, u, v = map(rational, theta)
    s = rational(s)
    if c <= 0 or min(a, b) < 0 or s <= 0:
        raise ValueError("invalid clock or biological rates")
    calibration(u, v)
    d = c + a + b
    return u + c*v*(2*(s+d) - 3*a)/(3*(s+c)*(s+d))


def infer_triplet(rates, frequencies):
    """Infer a regular triplet with rational parameters from exact frequencies."""
    rates = tuple(map(rational, rates))
    frequencies = tuple(map(probability, frequencies))
    if (len(rates) != len(frequencies) or len(rates) < 5 or min(rates) <= 0
            or len(set(rates)) != len(rates)):
        raise ValueError("need frequencies at distinct positive clock rates")
    design = [(s*s, s, 1, -s*p, -p) for s, p in zip(rates, frequencies)]
    rhs = [s*s*p for s, p in zip(rates, frequencies)]
    u, h, k, e, f = solve(design[:5], rhs[:5])
    delta = e*e - 4*f
    if delta <= 0:
        raise ValueError("expected distinct real poles")
    root = F(isqrt(delta.numerator), isqrt(delta.denominator))
    if root**2 != delta:
        raise ArithmeticError("this implementation requires rational poles")
    c, d = (e-root)/2, (e+root)/2
    if c <= 0 or h <= u*e:
        raise ValueError("expected positive coalescence and contrast")
    v = 3*(h-u*e)/(2*c)
    a = 2*d/3 - (k-u*f)/(c*v)
    b = d - c - a
    theta = c, a, b, u, v
    if (a <= 0 or a == 2*b
            or frequencies != tuple(triplet(theta, s) for s in rates)):
        raise ValueError("incompatible observations or a cancelled pole")
    return theta


def attribution(theta, s, rho):
    """Priority posterior in copy, exchange, sorting and mutation order."""
    c, a, b, u, v = map(rational, theta)
    s, rho = rational(s), probability(rho)
    lo, hi = calibration(u, v)
    if not lo <= rho <= hi:
        raise ValueError("infeasible misassignment")
    den = 1 - triplet((c, a, b, u, v), s)
    if not den:
        raise ValueError("conditioning event has zero probability")
    wrong = (2*rho + 1)/3 - u
    sorting = 2*s*(2*(1-rho)+v)/(9*(s+c+a))
    mutation = 2*(c+s/3)*(1-rho-v)/(3*(s+c+a))
    exchange = den - wrong - sorting - mutation
    return law(x / den for x in (wrong, exchange, sorting, mutation))


def alias(rates):
    """Construct regular triplets matching any four prescribed rates."""
    rates = tuple(map(rational, rates))
    if len(rates) != 4 or min(rates) <= 0:
        raise ValueError("expected four positive clock rates")
    p, m, q, n = (prod(s+i for s in rates)/k
                  for i, k in enumerate((6, 2, 2, 6), 1))
    scale = 1/(12*(1+p+q+m+n))
    a, other = 4*q/(3*(p+q)), 4*n/(3*(m+n))
    return ((F(1), a, 2-a, F(1, 3), 3*scale*(p+q)/2),
            (F(2), other, 2-other, F(1, 3)-scale, 3*scale*(m+n)/4))
