"""Finite endpoint derivatives and the stationary-root rate M-step."""
from dataclasses import dataclass
from decimal import Decimal

from tkf import endpoint_kernel


@dataclass(frozen=True)
class Jet:
    value: Decimal
    insertion: Decimal = Decimal(0)
    deletion: Decimal = Decimal(0)

    @staticmethod
    def coerce(value):
        return value if isinstance(value, Jet) else Jet(value)

    def __add__(self, other):
        other = self.coerce(other)
        return Jet(self.value + other.value, self.insertion + other.insertion,
                   self.deletion + other.deletion)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.value, -self.insertion, -self.deletion)

    def __sub__(self, other):
        return self + (-self.coerce(other))

    def __rsub__(self, other):
        return self.coerce(other) - self

    def __mul__(self, other):
        other = self.coerce(other)
        return Jet(self.value * other.value,
                   self.insertion * other.value + self.value * other.insertion,
                   self.deletion * other.value + self.value * other.deletion)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.coerce(other)
        value = self.value / other.value
        return Jet(value,
                   (self.insertion - value * other.insertion) / other.value,
                   (self.deletion - value * other.deletion) / other.value)

    def exp(self):
        value = self.value.exp()
        return Jet(value, value * self.insertion, value * self.deletion)


def endpoint_at(time, lam, mu, composition, substitution):
    decay = ((lam - mu) * time).exp()
    ratio = lam / mu
    zero = (1 - decay) / (1 - ratio * decay)
    return endpoint_kernel((-mu * time).exp(), ratio * zero, zero, composition, substitution)


def bridge(time, lam, mu, source, target, composition, substitution):
    """Return expected births, deaths and mortal exposure conditional on endpoints."""
    kernel = endpoint_at(time, Jet(lam, Decimal(1)), Jet(mu, deletion=Decimal(1)),
                         composition, substitution)
    output = kernel(source, target)
    a = lam * output.insertion / output.value
    b = mu * output.deletion / output.value
    exposure = (a - b + lam*time - (len(target) - len(source))) / (mu - lam)
    return a + lam * (exposure + time), b + mu * exposure, exposure


def stationary_m_step(root_length, loci, births, deaths, exposure, time):
    """Profile the constrained maximum, using bisection for the interior quadratic root."""
    A, C, B = root_length + births, births + deaths, exposure + time
    if min(A, C, B, exposure, loci) <= 0:
        raise ValueError("interior formula requires positive data statistics")
    low, high = Decimal(0), Decimal(1)
    for _ in range(160):
        r = (low + high) / 2
        numerator = A*exposure + r*(B*(A-C) - exposure*(A+loci)) + r*r*B*(C-A-loci)
        if numerator > 0:
            low = r
        else:
            high = r
    ratio = (low + high) / 2
    mu = C / (exposure + B*ratio)
    return ratio*mu, mu
