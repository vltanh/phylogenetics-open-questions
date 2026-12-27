"""Decimal enclosures. Operations round to nearest, then expand by one ulp."""

from dataclasses import dataclass
from decimal import Decimal, ROUND_HALF_EVEN, getcontext

getcontext().prec = 40
getcontext().rounding = ROUND_HALF_EVEN


@dataclass(frozen=True)
class Interval:
    lo: Decimal
    hi: Decimal

    @staticmethod
    def point(value):
        value = Decimal(value)
        if not value.is_finite():
            raise ValueError("interval inputs must be finite")
        return Interval(value, value)

    @staticmethod
    def outward(lo, hi):
        if not lo.is_finite() or not hi.is_finite():
            raise ArithmeticError("non-finite interval operation")
        return Interval(lo.next_minus(), hi.next_plus())

    def __add__(self, other):
        return self.outward(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return self.outward(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        products = [a * b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return self.outward(min(products), max(products))

    def __truediv__(self, other):
        if other.lo <= 0 <= other.hi:
            raise ArithmeticError("interval divisor contains zero")
        quotients = [a / b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return self.outward(min(quotients), max(quotients))

    def exp(self):
        return self.outward(self.lo.exp(), self.hi.exp())

    def ln(self):
        return self.outward(self.lo.ln(), self.hi.ln())

    def sqrt(self):
        if self.hi < 0:
            raise ArithmeticError("negative square root")
        return self.outward(max(self.lo, Decimal(0)).sqrt(), self.hi.sqrt())

    def square(self):
        lo = Decimal(0) if self.lo <= 0 <= self.hi else min(self.lo * self.lo, self.hi * self.hi)
        return self.outward(lo, max(self.lo * self.lo, self.hi * self.hi))

    def magnitude(self):
        return Interval.point(max(self.lo.copy_abs(), self.hi.copy_abs()))

    def contains(self, value):
        return self.lo <= value <= self.hi


zero = Interval.point(0)
one = Interval.point(1)
two = Interval.point(2)
four = Interval.point(4)


def isum(intervals):
    return sum(intervals, zero)
