#!/usr/bin/env python3
"""Exact rational enclosures for the GDL family-collision expectation.

Parameters a,p,q,c,rA,rB lie in [0,1), and describe the positive-geometric
stem tail, internal-edge extinction and positive tail, and three descendant
extinction probabilities.  No simulation or floating-point arithmetic is
used by enclose().  The optional closed_form() uses mpmath polylogarithms.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q


@dataclass(frozen=True)
class Parameters:
    a: Q
    p: Q
    q: Q
    c: Q
    rA: Q
    rB: Q

    def __post_init__(self):
        for key in self.__dataclass_fields__:
            x = Q(getattr(self, key))
            object.__setattr__(self, key, x)
            if not 0 <= x < 1:
                raise ValueError(f"{key} must be in [0,1)")

    @property
    def b(self):
        return (1-self.p)*(1-self.q)

    def pgf(self, z):
        return self.p+self.b*z/(1-self.q*z)

    def tilted_pgf(self, t, z):
        g = self.pgf(z)
        return (1-self.a)*t*g/(1-self.a*t*g)

    def inclusion(self, f):
        return f(Q(1))-f(self.rA)-f(self.rB)+f(self.rA*self.rB)

    def survival(self):
        return (self.inclusion(lambda z: self.tilted_pgf(Q(1), z))
                - self.inclusion(lambda z: self.tilted_pgf(self.c, z)))

    def kernel_parameters(self, t):
        A = 1-self.a*t*self.p
        return self.q+self.a*t*self.b/A, (1-self.a)*t*self.b/A**2


def enclose(par: Parameters, terms: int):
    """Return exact (lower, upper) and unconditional omitted-mass bound.

    The omitted collision numerator is bounded by P(S > terms), because
    the collision statistic and the survival indicator both lie in [0,1].
    """
    if terms < 1:
        raise ValueError("terms must be positive")
    Z = par.survival()
    assert Z >= (1-par.a)*par.b*(1-par.c)*(1-par.rA)*(1-par.rB) > 0
    w1, C1 = par.kernel_parameters(Q(1))
    wc, Cc = par.kernel_parameters(par.c)
    U1 = Uc = Q(0)
    w1power = wcpower = Q(1)
    pa = pb = Q(1)
    numerator = Q(0)
    for s in range(1, terms+1):
        # U_m = sum_{j=0}^m (j+1) w^j q^(m-j), with m=s-1.
        U1 = par.q*U1+s*w1power
        Uc = par.q*Uc+s*wcpower
        K1 = 2*U1-s*w1power
        Kc = 2*Uc-s*wcpower
        collision_mass = (C1*K1-Cc*Kc)/(s*s)
        assert collision_mass >= 0
        pa *= par.rA
        pb *= par.rB
        numerator += collision_mass*(1-pa)*(1-pb)
        w1power *= w1
        wcpower *= wc
    tail = C1*w1power/(1-w1)
    lower = numerator/Z
    upper = min(Q(1), (numerator+tail)/Z)
    assert 0 <= lower <= upper <= 1
    return lower, upper, tail


def closed_form(par: Parameters, digits=60):
    """The explicit two-polylogarithm expression; numerical, not a certificate."""
    import mpmath as mp
    with mp.workdps(digits):
        def m(x):
            return mp.mpf(x.numerator)/x.denominator

        def F(t, z):
            w, C = par.kernel_parameters(t)
            q, w, z, C = map(m, (par.q, w, z, C))
            if C == 0:
                return mp.mpf(0)
            if w == q:
                return C*z/(1-q*z)
            d = w-q
            return C*(2*q/d**2*(mp.polylog(2, q*z)-mp.polylog(2, w*z))
                      -(q+w)/(w*d)*mp.log(1-w*z))

        numerator = (par.inclusion(lambda z: F(Q(1), z))
                     - par.inclusion(lambda z: F(par.c, z)))
        return +(numerator/m(par.survival()))


if __name__ == "__main__":
    par = Parameters(Q(1, 2), Q(1, 3), Q(1, 4), Q(1, 5), Q(2, 5), Q(1, 2))
    lo, hi, _ = enclose(par, 80)
    print("parameters:", par)
    print("survival probability:", par.survival())
    print("certified interval:", float(lo), float(hi))
    print("certified width:", float(hi-lo))
    print("closed form:", closed_form(par))
