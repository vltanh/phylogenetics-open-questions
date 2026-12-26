"""Rational certificates for quartet comparison. All lengths enter as fidelities."""
from fractions import Fraction as F
from itertools import product
from math import prod


def moments(theta):
    a, b, c, d, e = theta
    return (a*b, c*d, a*c*e, b*d*e, a*d*e, b*c*e, a*b*c*d)


def mixed(first, second, w):
    return tuple(w*x + (1-w)*y for x, y in zip(moments(first), moments(second)))


def pattern(q, spins):
    a, b, c, d = spins
    chi = (a*b, c*d, a*c, b*d, a*d, b*c, a*b*c*d)
    return F(1 + sum(x*y for x, y in zip(q, chi)), 16)


def hidden(theta, spins):
    u = 0
    for x, y in product((-1, 1), repeat=2):
        signs = [a*b for a, b in zip((x, x, y, y), spins)] + [x*y]
        u += prod(1 + t*s for t, s in zip(theta, signs))
    return F(u, 64)


def alternation(r, s, u):
    """All minimizing splits, including a tie. Use exact rational inputs in (0,1)."""
    if not all(0 < x < 1 for x in (r, s, u)):
        raise ValueError("Interior fidelities required")
    sign = u*(r*r + s*s) - 2*r*s
    return [k for k, win in (("12|34", sign <= 0), ("13|24", sign >= 0)) if win]


def log_bounds(x, n=20):
    """Enclose -log(x) for rational 0 < x <= 1 by the odd power series."""
    z = (1-x)/(1+x)
    assert 0 <= z < 1
    lo = 2*sum(z**(2*i+1)/(2*i+1) for i in range(n))
    return lo, lo + 2*z**(2*n+1)/((2*n+1)*(1-z*z))


def product_cdf(t, degree):
    def polynomial(h):
        return t*(1+h+(h*h/2 if degree == 3 else 0))

    assert degree in (2, 3)
    return tuple(map(polynomial, log_bounds(t)))


def events():
    L = F(15, 1000)
    low = F(22, 100)
    high = F(33, 100)
    assert F(46, 100)*low >= F(1, 10)
    assert F(54, 100)*high + L*L <= F(18, 100)
    assert F(15, 100)**2 + F(18, 100)**2 < (
        (F(82, 100)**2 - 2*L) * F(85, 100)**2 / 8)
    for degree, ways in [(3, 4), (2, 2)]:
        a, b = product_cdf(low, degree)
        c, d = product_cdf(high, degree)
        factor = ways * F(8, 100) * L**4
        yield factor * (c-b)**2, factor * (d-a)**2


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**j * value * determinant([r[:j]+r[j+1:] for r in rows[1:]])
               for j, value in enumerate(rows[0]) if value)


def jacobian(theta):
    return [[x-y for x, y in zip(moments(theta[:i]+[1]+theta[i+1:]),
                                moments(theta[:i]+[0]+theta[i+1:]))]
            for i in range(5)]


def eliminate(first, second):
    def polys(w):
        a, b, c, d, e, f, g = mixed(first, second, w)
        return a*b-e*f, c*d-g

    def coeff(t):
        zero, one, two = t
        u = F(two-2*one+zero, 2)
        return zero, one-zero-u, u

    (a, b, c), (d, e, f) = map(coeff, zip(*(polys(w) for w in range(3))))
    return (c*d-f*a)**2 - (c*e-f*b)*(b*d-e*a)


def audit():
    assert determinant(jacobian([1]*5) + jacobian([0, 1, 0, 1, 1])[:2]) == 4
    assert eliminate([2, 1, 2, 1, 0], [1, 1, 1, 1, 0]) == 4
    for t in product((F(0), F(2, 5), F(1)), repeat=5):
        for spins in product((-1, 1), repeat=4):
            assert pattern(moments(t), spins) == hidden(t, spins)
    r, s = F(4, 5), F(1, 10)
    threshold = 2*r*s/(r*r+s*s)
    assert alternation(r, s, threshold) == ["12|34", "13|24"]
    assert alternation(r, s, threshold/2) == ["12|34"]
    assert alternation(r, s, (threshold+1)/2) == ["13|24"]
    lo, hi = log_bounds(F(1, 2))
    assert F(306852819, 10**9) < 1-hi < 1-lo < F(306852820, 10**9)
    wrong, right = events()
    assert F(1412, 10**13) < wrong[0] < wrong[1] < F(1413, 10**13)
    assert F(1, 10**10) < right[0]
    print("Elimination, Jacobian, Fourier identities and probability certificates passed.")


if __name__ == "__main__":
    audit()
