"""Exact Q[exp(-1)] arithmetic for the unit-edge coalescent score."""

from fractions import Fraction as F


class UnitValue:
    """A rational polynomial evaluated at exp(-1), constant coefficient first."""

    def __init__(self, coeff):
        a = list(map(F, coeff))
        while a and not a[-1]:
            a.pop()
        self.coeff = tuple(a)

    @staticmethod
    def lift(x):
        return x if isinstance(x, UnitValue) else UnitValue([x])

    def __neg__(self):
        return UnitValue(-x for x in self.coeff)

    def __add__(self, other):
        b = self.lift(other).coeff
        c = list(self.coeff) + [F(0)] * max(0, len(b) - len(self.coeff))
        for i, x in enumerate(b):
            c[i] += x
        return UnitValue(c)

    __radd__ = __add__

    def __sub__(self, other):
        return self + -self.lift(other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        b = self.lift(other).coeff
        c = [F(0)] * (len(self.coeff) + len(b))
        for i, x in enumerate(self.coeff):
            for j, y in enumerate(b):
                c[i+j] += x*y
        return UnitValue(c)

    __rmul__ = __mul__

    def __pow__(self, n):
        if not isinstance(n, int) or n < 0:
            raise ValueError("nonnegative integer exponent required")
        value = UnitValue([1])
        base = self
        while n:
            if n % 2:
                value *= base
            n //= 2
            if n:
                base *= base
        return value

    def enclosure(self, order):
        """Horner enclosure from consecutive alternating Taylor sums."""
        if not isinstance(order, int) or order < 1:
            raise ValueError("positive Taylor order required")
        term = high = F(1)
        for i in range(1, order + 1):
            term *= F(-1, i)
            high += term
        low, high = sorted((high, high - term))
        a = b = F(0)
        for c in reversed(self.coeff):
            a, b = min(a*low, a*high) + c, max(b*low, b*high) + c
        return a, b

    def __eq__(self, other):
        return self.coeff == self.lift(other).coeff

    def __lt__(self, other):
        diff = self - other
        if not diff.coeff:
            return False
        k = 8
        while True:
            lo, hi = diff.enclosure(k)
            if hi < 0:
                return True
            if lo > 0:
                return False
            k *= 2

    def __gt__(self, other):
        return self.lift(other) < self

    def __repr__(self):
        return "UnitValue(" + repr(self.coeff) + ")"


UNIT = UnitValue([0, 1])
