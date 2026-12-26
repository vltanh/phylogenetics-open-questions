"""Rational interval refinement for a collapsed holding-time MH decision."""
from fractions import Fraction as F
from math import factorial
from secrets import randbits


class HoldingSeries:
    """Track one homogeneous coefficient for every prefix, degree by degree."""

    def __init__(self, exits, horizon):
        horizon = F(horizon)
        self.maximum_exit = max(exits)
        self.gaps = [horizon * (self.maximum_exit - x) for x in exits]
        self.delta = max(self.gaps)
        self.n = len(exits) - 1
        self.degree = 0
        self.prefix = [F(1)] * len(exits)
        self.partial = F(1)
        self.ratio = F(1)
        self.next_omitted = self.delta

    def advance(self):
        prior_prefix = F(0)
        for i, gap in enumerate(self.gaps):
            self.prefix[i] = prior_prefix + gap * self.prefix[i]
            prior_prefix = self.prefix[i]
        self.degree += 1
        self.ratio /= self.n + self.degree
        self.partial += self.ratio * self.prefix[-1]
        self.next_omitted *= self.delta / (self.degree + 1)

    def enclosure(self):
        contraction = self.delta / (self.degree + 2)
        if contraction >= 1:
            return None
        return self.partial, self.partial + self.next_omitted / (1 - contraction)


class ExponentialSeries:
    def __init__(self, x):
        self.x = abs(F(x))
        self.neg = x < 0
        self.degree = 0
        self.partial = F(1)
        self.term = self.x

    def advance(self):
        self.partial += self.term
        self.degree += 1
        self.term *= self.x / (self.degree + 1)

    def enclosure(self):
        contraction = self.x / (self.degree + 2)
        if contraction >= 1:
            return None
        lo = self.partial
        hi = lo + self.term / (1 - contraction)
        if self.neg:
            return 1 / hi, 1 / lo
        return lo, hi


def decide(current, proposed, t, ratio, threshold=None):
    """Return the exact decision and its stage, assuming positive rational path weights.

    current/proposed contain exit rates including the terminal exit rate.
    ratio excludes integrated times and includes the reverse/forward proposal ratio.
    The optional rational threshold is for deterministic verification and must
    differ from the exact acceptance boundary. By default draw uniform bits.
    """
    lo_u = hi_u = F(threshold) if threshold is not None else F(0)
    scale = F(1)
    a = HoldingSeries(tuple(map(F, current)), F(t))
    b = HoldingSeries(tuple(map(F, proposed)), F(t))
    exp = ExponentialSeries(F(t)*(a.maximum_exit - b.maximum_exit))
    constant = F(ratio) * F(t)**(b.n-a.n) * F(factorial(a.n), factorial(b.n))
    while True:
        if threshold is None:
            scale /= 2
            lo_u += scale * randbits(1)
            hi_u = lo_u + scale
        left, right, prefactor = a.enclosure(), b.enclosure(), exp.enclosure()
        if all(v is not None for v in (left, right, prefactor)):
            low = min(1, constant * prefactor[0] * right[0] / left[1])
            high = min(1, constant * prefactor[1] * right[1] / left[0])
            if hi_u < low:
                return True, a.degree
            if lo_u > high:
                return False, a.degree
        for series in (a, b, exp):
            series.advance()


def polynomial_coefficient(gaps, k):
    """Independent enumeration for small test inputs."""
    if not gaps:
        return int(k == 0)
    return sum(gaps[0]**j * polynomial_coefficient(gaps[1:], k-j)
               for j in range(k+1))
