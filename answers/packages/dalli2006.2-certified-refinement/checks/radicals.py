"""Exact radical comparisons reused from the StrAl pair-arc draft (PR 1484)."""

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import isqrt


@dataclass(frozen=True)
class RealScore:
    terms: tuple

    @staticmethod
    def rational(value):
        value = Fraction(value)
        return RealScore(((1, value),)) if value else RealScore(())

    def __add__(self, other):
        terms = dict(self.terms)
        for radicand, coeff in other.terms:
            terms[radicand] = terms.get(radicand, 0) + coeff
        return RealScore(tuple(sorted((k, v) for k, v in terms.items() if v)))

    def scale(self, multiplier):
        multiplier = Fraction(multiplier)
        return RealScore(tuple((k, multiplier * v) for k, v in self.terms)) if multiplier else ZERO

    def __sub__(self, other):
        return self + other.scale(-1)

    def sign(self):
        if not self.terms:
            return 0
        # Distinct squarefree radicals are linearly independent over the rationals,
        # so a nonempty normalized sum must be bounded away from zero eventually.
        scale = 1
        while True:
            lower = upper = Fraction(0)
            for radicand, coeff in self.terms:
                if radicand == 1:
                    first = last = Fraction(1)
                else:
                    bound = isqrt(radicand * scale * scale)
                    first, last = Fraction(bound, scale), Fraction(bound + 1, scale)
                lo, hi = sorted((coeff * first, coeff * last))
                lower += lo
                upper += hi
            if lower > 0:
                return 1
            if upper < 0:
                return -1
            scale <<= 8

    def __lt__(self, other):
        return (self - other).sign() < 0

    def __str__(self):
        if not self.terms:
            return "0"
        return " + ".join(str(v) if k == 1 else f"{v}*sqrt({k})" for k, v in self.terms)


ZERO = RealScore(())


@lru_cache(maxsize=4096)
def sqrt_rational(rational):
    rational = Fraction(rational)
    if rational < 0:
        raise ValueError("pairing-probability roots must be nonnegative")
    if not rational:
        return ZERO
    # sqrt(a/b) = sqrt(a*b)/b, then pull out square factors.
    n = rational.numerator * rational.denominator
    absolute = isqrt(n)
    if absolute * absolute == n:
        return RealScore.rational(Fraction(absolute, rational.denominator))
    outside = 1
    radicand = 1
    divisor = 2
    while divisor * divisor <= n:
        power = 0
        while n % divisor == 0:
            power += 1
            n //= divisor
        outside *= divisor ** (power // 2)
        radicand *= divisor ** (power % 2)
        divisor += 1
    return RealScore(((radicand * n, Fraction(outside, rational.denominator)),))
