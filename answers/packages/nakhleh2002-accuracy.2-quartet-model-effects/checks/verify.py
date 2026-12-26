#!/usr/bin/env python3
"""Certify the benchmark-scale comparisons using rational intervals."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import factorial


@dataclass(frozen=True)
class Interval:
    lower: F
    upper: F

    @classmethod
    def point(cls, value):
        return cls(F(value), F(value))

    @staticmethod
    def coerce(value):
        return value if isinstance(value, Interval) else Interval.point(value)

    def __add__(self, other):
        other = self.coerce(other)
        return Interval(self.lower + other.lower, self.upper + other.upper)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.upper, -self.lower)

    def __sub__(self, other):
        return self + -self.coerce(other)

    def __rsub__(self, other):
        return self.coerce(other) - self

    def __mul__(self, other):
        other = self.coerce(other)
        endpoints = [a * b for a, b in product((self.lower, self.upper),
                                              (other.lower, other.upper))]
        return Interval(min(endpoints), max(endpoints))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.coerce(other)
        assert other.lower > 0 or other.upper < 0
        inverse = Interval(1 / other.upper, 1 / other.lower)
        return self * inverse

    def __pow__(self, exponent):
        assert exponent >= 0
        assert self.lower >= 0
        return Interval(self.lower**exponent, self.upper**exponent)


def exp_minus_unit():
    t = F(1, 15)
    lower = sum((-t)**i / factorial(i) for i in range(16))
    upper = lower + t**16 / factorial(16)
    return Interval(lower, upper)


def character(a, g):
    return (-1)**((a & g).bit_count())


def lambdas(rates):
    return tuple(sum(rates[g] * (1 - character(a, g)) for g in range(1, 4))
                 for a in range(4))


def scaled_squared_noise(lam, laplace, laplace_first):
    ell = F(1, 5)
    weights = {a: Interval.point(F(1, 4)) / laplace_first(2 * lam[a] * ell)
               for a in range(1, 4)}
    nj = Interval.point(0)
    for a, b in product(range(1, 4), repeat=2):
        left = lam[a ^ b] * ell
        right = (lam[a] + lam[b]) * ell
        centered_square = laplace(2 * left) - 2 * laplace(left + right) + laplace(2 * right)
        nj += weights[a] * weights[b] * centered_square

    a_slope = sum(lam[a ^ b] * laplace_first(2 * (lam[a] + lam[b]) * ell)
                  for a, b in product(range(4), repeat=2)) / 16
    informative = Interval.point(0)
    for a, b, c, d in product(range(4), repeat=4):
        coeff = 16 * (a == b and c == d) - 4 * (a ^ b ^ c ^ d == 0)
        if coeff:
            informative += coeff * laplace((lam[a] + lam[b] + lam[c] + lam[d]) * ell)
    mp = (informative / 128) / (a_slope * a_slope)
    return nj, mp


def check_direct_star_enumeration():
    # Replacing exp(-1/15) by a rational x gives an exact homogeneous kernel
    # at a slightly adjusted common pendant length. All distances are relative.
    q = (0, F(1, 6), F(1, 6), F(2, 3))
    lam = lambdas(q)
    x = F(15, 16)
    c = tuple(x**int(3 * v) for v in lam)
    pendant = [sum(character(a, g) * c[a] for a in range(4)) / 4 for g in range(4)]
    assert all(value > 0 for value in pendant) and sum(pendant) == 1
    w = [F(1, 4) / u**2 for u in c]
    expected = 4 * sum(w[a] * w[b] * (c[a ^ b] - c[a] * c[b])**2
                       for a, b in product(range(1, 4), repeat=2))
    mean = second = mean_second = cov = info = F(0)
    for g0, g1, g2, g3 in product(range(4), repeat=4):
        prob = pendant[g0] * pendant[g1] * pendant[g2] * pendant[g3]
        def score(g, h, i, j):
            return sum(w[a] * (character(a, g) - character(a, h))
                       * (character(a, i) - character(a, j)) for a in range(1, 4))
        first = score(g0, g3, g1, g2)
        other = score(g0, g2, g1, g3)
        mean += prob * first
        mean_second += prob * other
        second += prob * first**2
        cov += prob * first * other
        info += prob * (g0 == g1 and g2 == g3 and g0 != g2)
    assert mean == mean_second == 0
    assert second == expected and cov == expected / 2
    assert info == sum(p**2 for p in pendant)**2 - sum(p**4 for p in pendant)


def check_benchmark():
    x = exp_minus_unit()

    def homogeneous(s):
        exponent = 15 * s
        assert exponent.denominator == 1
        return x ** exponent.numerator

    def gamma(s):
        return Interval.point(1 / (1 + s))

    def gamma_first(s):
        return Interval.point(1 / (1 + s)**2)

    cases = [
        ("JC", F(1, 3), False, ("0.357", "0.359"), ("0.359", "0.361")),
        ("K2P", F(1, 6), False, ("0.429", "0.431"), ("0.424", "0.427")),
        ("JC+Gamma", F(1, 3), True, ("0.487", "0.489"), ("0.489", "0.492")),
        ("K2P+Gamma", F(1, 6), True, ("0.584", "0.586"), ("0.563", "0.565")),
    ]
    for name, beta, use_gamma, nj_bounds, mp_bounds in cases:
        laplace, first = (gamma, gamma_first) if use_gamma else (homogeneous, homogeneous)
        rate = lambdas((0, beta, beta, 1 - 2 * beta))
        nj, mp = scaled_squared_noise(rate, laplace, first)
        for value, (lo, hi) in zip((nj, mp), (nj_bounds, mp_bounds)):
            assert F(lo)**2 < value.lower <= value.upper < F(hi)**2, name
        print(f"{name:10s} NJ {nj_bounds}, MP {mp_bounds}")


if __name__ == "__main__":
    check_direct_star_enumeration()
    check_benchmark()
