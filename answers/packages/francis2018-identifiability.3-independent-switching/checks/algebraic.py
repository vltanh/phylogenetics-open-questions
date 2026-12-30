"""Exact comparisons of polynomial values at separately isolated roots in (0,1)."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product as pairs

from exceptions import add, certificate, evaluate, mean_poly, product, remainder, trim


def derivative(p):
    return tuple(i*c for i, c in enumerate(p) if i)


@lru_cache(maxsize=512)
def sturm(p):
    if not p:
        raise ValueError("A nonzero polynomial is required.")
    seq = [p]
    d = derivative(p)
    while d:
        seq.append(d)
        p, d = d, tuple(-v for v in remainder(p, d))
    return tuple(seq)


def count(p, lo, hi):
    """Count distinct roots in the open interval, including for repeated factors."""
    def variation(t, side):
        signs = []
        for poly in sturm(p):
            sign = 1
            while (value := evaluate(poly, t)) == 0:
                poly = derivative(poly)
                sign *= side
            signs.append(value*sign > 0)
        return sum(a != b for a, b in zip(signs, signs[1:]))

    return variation(lo, 1) - variation(hi, -1)


@dataclass
class Root:
    polynomial: tuple
    lo: Q
    hi: Q

    def refine(self):
        if self.lo == self.hi:
            return
        mid = (self.lo + self.hi)/2
        if evaluate(self.polynomial, mid) == 0:
            self.lo = self.hi = mid
        elif count(self.polynomial, self.lo, mid):
            self.hi = mid
        else:
            self.lo = mid

    def bounds(self, p):
        lo = hi = Q(0)
        for i, c in enumerate(p):
            a, b = c*self.lo**i, c*self.hi**i
            lo += min(a, b)
            hi += max(a, b)
        return lo, hi


def isolated(p):
    """Disjoint open isolating intervals, with rational midpoint roots separate."""
    p = trim(map(Q, p))
    stack = [(Q(0), Q(1))]
    while stack:
        lo, hi = stack.pop()
        n = count(p, lo, hi)
        if n == 1:
            yield Root(p, lo, hi)
        elif n > 1:
            mid = (lo+hi)/2
            if evaluate(p, mid) == 0:
                yield Root(p, mid, mid)
            stack.extend(((lo, mid), (mid, hi)))


@lru_cache(maxsize=1024)
def annihilator(p, f):
    """Find a linear relation among powers of p in Q[T]/(f)."""
    pivots = {}
    power = (Q(1),)
    for i in range(len(f)):
        row = power
        coeffs = (Q(0),)*i + (Q(1),)
        while row and len(row) in pivots:
            old, basis = pivots[len(row)]
            factor = -row[-1]/old[-1]
            row, coeffs = add(row, old, factor), add(coeffs, basis, factor)
        if not row:
            return coeffs
        pivots[len(row)] = (row, coeffs)
        power = remainder(product(power, p), f)
    raise ArithmeticError("Missing quotient-space dependence.")


def same_value(x, p, y, q):
    """Decide p(x)=q(y) by separating roots of a common annihilator."""
    p, q = trim(map(Q, p)), trim(map(Q, q))
    h = None
    while True:
        a, b = x.bounds(p)
        c, d = y.bounds(q)
        if b < c or d < a:
            return False
        if a == b == c == d:
            return True
        if h is None:
            h = product(annihilator(p, x.polynomial), annihilator(q, y.polynomial))
        lo, hi = min(a, c), max(b, d)
        if count(h, lo-(hi-lo), hi+(hi-lo)) == 1:
            return True
        x.refine()
        y.refine()


def matches(F, G):
    """Yield x,r,y,s for every pair of matching fidelities x**r and y**s."""
    r, p = certificate(F, G)
    s, q = certificate(G, F)
    for x, y in pairs(isolated(p), isolated(q)):
        if all(same_value(x, mean_poly(F[i], r), y, mean_poly(G[i], s)) for i in F):
            yield x, r, y, s
