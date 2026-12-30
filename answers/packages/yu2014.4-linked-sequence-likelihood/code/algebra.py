"""Sparse rational polynomials and certified optimization over the unit cube."""

from dataclasses import dataclass
from fractions import Fraction as Q
from heapq import heappop, heappush
from itertools import count, product
from math import comb, prod


def _rational(x):
    if not isinstance(x, (int, Q)):
        raise ValueError("expected an integer or a Fraction")
    return Q(x)


@dataclass(frozen=True)
class Poly:
    """Terms are sorted pairs of a monomial (variable, power) tuple and its coefficient."""

    terms: tuple

    @staticmethod
    def make(items):
        r = {}
        for k, v in items:
            r[k] = r.get(k, 0) + v
        return Poly(tuple(sorted((k, v) for k, v in r.items() if v)))

    @staticmethod
    def cast(x):
        if isinstance(x, Poly):
            return x
        v = _rational(x)
        return Poly((((), v),)) if v else Poly(())

    def __bool__(self):
        return bool(self.terms)

    def __neg__(self):
        return Poly(tuple((k, -v) for k, v in self.terms))

    def __add__(self, other):
        other = self.cast(other)
        if not self:
            return other
        if not other:
            return self
        return self.make(self.terms + other.terms)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-self.cast(other))

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        other = self.cast(other)

        def multiply(left, right):
            if not left:
                return right
            if not right:
                return left
            powers = dict(left)
            for v, k in right:
                powers[v] = powers.get(v, 0) + k
            return tuple(sorted(powers.items()))

        return self.make((multiply(a, b), s*t)
                         for a, s in self.terms for b, t in other.terms)

    __rmul__ = __mul__

    def __pow__(self, e):
        if not isinstance(e, int) or e < 0:
            raise ValueError("a nonnegative integer exponent is required")
        x, y = self, self.cast(1)
        while e:
            if e & 1:
                y *= x
            e //= 2
            if e:
                x *= x
        return y

    @property
    def variables(self):
        return tuple(sorted({v for tag, _ in self.terms for v, _ in tag}))

    @property
    def variation(self):
        return sum((abs(c) * sum(k for _, k in tag) for tag, c in self.terms), Q(0))

    def __call__(self, x):
        return sum((a * prod(_rational(x[v])**k for v, k in tag)
                    for tag, a in self.terms), Q(0))

    def upper(self, lo, hi):
        for v in self.variables:
            if not 0 <= _rational(lo[v]) <= _rational(hi[v]) <= 1:
                raise ValueError("invalid box")
        return sum((a * prod((hi if a > 0 else lo)[v]**k for v, k in tag)
                    for tag, a in self.terms), Q(0))


def variable(name):
    if not isinstance(name, str) or not name:
        raise ValueError("expected a nonempty variable name")
    return Poly(((((name, 1),), Q(1)),))


@dataclass(frozen=True)
class Fit:
    winner: object
    point: dict
    likelihood: Q
    ceiling: Q

    @property
    def gap(self):
        return self.ceiling - self.likelihood


def grid(models, divisions):
    """Return a grid maximizer and a common upper bound on the closed cubes."""
    if not models or not isinstance(divisions, int) or divisions < 1:
        raise ValueError("expected candidates and a positive integer grid size")
    best, upper = None, None
    for label, p in models.items():
        p = Poly.cast(p)
        names = p.variables
        for indexes in product(range(divisions), repeat=len(names)):
            lo = dict(zip(names, (Q(j, divisions) for j in indexes)))
            hi = dict(zip(names, (Q(j+1, divisions) for j in indexes)))
            value, bound = p(hi), p.upper(lo, hi)
            if best is None or value > best[2]:
                best = (label, hi, value)
            if upper is None or bound > upper:
                upper = bound
    return Fit(*best, upper)



def maximize(models, tolerance, limit=10000):
    """Split the largest upper bound first. Check Fit.gap if a split limit is set."""
    tolerance = _rational(tolerance)
    if not models or tolerance <= 0:
        raise ValueError("expected candidates and a positive tolerance")
    if limit is not None and (not isinstance(limit, int) or limit < 0):
        raise ValueError("expected a nonnegative split limit or None")
    heap, serial, best = [], count(), None

    def visit(label, p, lo, hi):
        nonlocal best
        mid = {k: (lo[k] + hi[k])/2 for k in lo}
        for at in (hi, mid):
            value = p(at)
            if best is None or value > best[2]:
                best = (label, at, value)
        bound = p.upper(lo, hi)
        if bound > best[2]:
            heappush(heap, (-bound, next(serial), label, p, lo, hi))

    for label, p in models.items():
        p = Poly.cast(p)
        visit(label, p, dict.fromkeys(p.variables, Q(0)), dict.fromkeys(p.variables, Q(1)))
    steps = 0
    while heap and -heap[0][0] > best[2] + tolerance and (limit is None or steps < limit):
        _, _, label, p, lo, hi = heappop(heap)
        v = max(lo, key=lambda k: hi[k] - lo[k])
        half = {v: (lo[v] + hi[v])/2}
        visit(label, p, lo, hi | half)
        visit(label, p, lo | half, hi)
        steps += 1
    return Fit(*best, max(-heap[0][0], best[2]) if heap else best[2])


def bernstein_upper(p):
    """Bound p on the closed cube and check the slack as a positive expansion."""
    p = Poly.cast(p)
    if not p.variables:
        return p({})
    names = p.variables
    monomials = {tuple(dict(m).get(v, 0) for v in names): c for m, c in p.terms}
    degrees = tuple(max(m[i] for m in monomials) for i in range(len(names)))

    def apply(coeffs, i, row):
        out = {}
        for m, c in coeffs.items():
            for j, w in row(m[i]):
                k = m[:i]+(j,)+m[i+1:]
                out[k] = out.get(k, 0) + w*c
        return {k: v for k, v in out.items() if v}

    coeff = monomials
    for i, d in enumerate(degrees):
        # x^k = sum_{j>=k} binom(j,k) B_{d,j}(x) / binom(d,k).
        coeff = apply(coeff, i, lambda k: ((j, Q(comb(j, k), comb(d, k)))
                                           for j in range(k, d+1)))
    indices = tuple(product(*(range(d+1) for d in degrees)))
    upper = max(coeff.get(j, Q(0)) for j in indices)
    slack = {m: (upper - coeff.get(m, 0))*prod(comb(d, j) for d, j in zip(degrees, m))
             for m in indices}
    assert all(c >= 0 for c in slack.values())
    # Expand each x^j(1-x)^(d-j) independently and check equality to upper - p.
    for i, d in enumerate(degrees):
        slack = apply(slack, i, lambda j: ((j+t, (-1)**t * comb(d-j, t))
                                          for t in range(d-j+1)))
    target = {m: -w for m, w in monomials.items()}
    zero = (0,)*len(names)
    target[zero] = target.get(zero, 0) + upper
    assert slack == {m: w for m, w in target.items() if w}
    return upper
