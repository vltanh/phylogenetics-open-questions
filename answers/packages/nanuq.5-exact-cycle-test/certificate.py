"""Rational sign certificates for a Bernstein tail on a closed interval."""

from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from math import comb


def trim(values):
    a = list(map(Fraction, values))
    while a and not a[-1]:
        a.pop()
    return tuple(a)


def polynomial(controls):
    """Convert Bernstein controls on [0,1] to coefficients in increasing powers."""
    d = list(map(Fraction, controls))
    n = len(d) - 1
    out = []
    for k in range(n + 1):
        out.append(comb(n, k) * d[0])
        d = [y - x for x, y in zip(d, d[1:])]
    return trim(out)


def evaluate_power(poly, x):
    value = Fraction()
    for a in reversed(poly):
        value = value * x + a
    return value


def multiply(a, b):
    result = [Fraction()] * (len(a) + len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return trim(result)


def divide(a, b):
    if not b:
        raise ZeroDivisionError("zero divisor polynomial")
    quotient = [Fraction()] * max(0, len(a) + 1 - len(b))
    while len(a) >= len(b):
        k = len(a) - len(b)
        c = a[-1] / b[-1]
        quotient[k] = c
        a = trim(a[:k] + tuple(x - c * y for x, y in zip(a[k:], b, strict=True)))
    return trim(quotient), a


def exact_divide(a, b):
    q, rem = divide(a, b)
    if rem:
        raise ArithmeticError("inexact polynomial division")
    return q


def monic_gcd(a, b):
    while b:
        a, b = b, divide(a, b)[1]
        if b:
            b = tuple(x / b[-1] for x in b)
    return tuple(x / a[-1] for x in a)


def square_part(f):
    """Write f=g^2 h with h square-free, or h=0 for f=0."""
    g = (Fraction(1),)
    h = g
    while f:
        deriv = trim(i * f[i] for i in range(1, len(f)))
        d = monic_gcd(f, deriv)
        if len(d) == 1:
            break
        distinct = exact_divide(f, d)
        repeated = monic_gcd(distinct, d)
        g = multiply(g, repeated)
        h = multiply(h, exact_divide(distinct, repeated))
        f = exact_divide(d, repeated)
    return g, multiply(h, f)


def restriction(h, l, r):
    """Controls for h(l+(r-l)t), by affine substitution and basis conversion."""
    n = len(h) - 1
    if n < 0:
        return (Fraction(),)
    shifted = [sum(h[j] * comb(j, k) * l ** (j-k) for j in range(k, n + 1))
               * (r-l)**k / comb(n, k) for k in range(n + 1)]
    return tuple(sum(shifted[k] * comb(i, k) for k in range(i + 1))
                 for i in range(n + 1))


@dataclass(frozen=True)
class SignCertificate:
    """A strict tail witness or a squared factor and a nonnegative remainder cover."""

    witness: Fraction | None
    squared: tuple = ()
    remainder: tuple = ()
    cover: tuple = ()

    def check(self, controls, floor, level):
        l, level = Fraction(floor), Fraction(level)
        if not controls or not 0 <= l < 1:
            raise ValueError("expected controls and a floor in [0,1)")
        f = polynomial(level - Fraction(c) for c in controls)
        if self.witness is not None:
            w = Fraction(self.witness)
            if l <= w <= 1 and evaluate_power(f, w) < 0:
                return "retain"
            raise ValueError("witness does not give a strict tail excess")
        g, h = trim(self.squared), trim(self.remainder)
        if multiply(multiply(g, g), h) != f:
            raise ValueError("square factorization failed")
        for a, b in self.cover:
            a, b = Fraction(a), Fraction(b)
            if a != l or not a < b <= 1 or min(restriction(h, a, b)) < 0:
                raise ValueError("invalid control cover")
            l = b
        if l != 1:
            raise ValueError("incomplete control cover")
        return "reject"


def exact_sign(controls, floor, level):
    """Decide whether max B ≤ level, including ties at nonrational maximizers."""
    floor, level = Fraction(floor), Fraction(level)
    if not controls or not 0 <= floor < 1:
        raise ValueError("expected controls and a floor in [0,1)")
    f = polynomial(level - Fraction(c) for c in controls)
    g, h = square_part(f)
    leaves = []
    queue = deque([(floor, Fraction(1))])
    while queue:
        a, b = queue.popleft()
        if min(restriction(h, a, b)) >= 0:
            leaves.append((a, b))
            continue
        for w in (a, b):
            if evaluate_power(f, w) < 0:
                return SignCertificate(w)
        mid = (a + b) / 2
        queue.extend(((a, mid), (mid, b)))
    return SignCertificate(None, g, h, tuple(sorted(leaves)))
