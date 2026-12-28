"""Exact local intersection and target tests for rational switch tables.

A taxon or port subset is a bit mask. A character assignment uses two bits
per position. Fourier tables are indexed by the resulting integer. Output
spectra use a common power of two as their exponent.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, lcm, prod

Spectrum = tuple[Q, Q, Q, Q]
IDENTITY: Spectrum = (Q(1),) * 4


def _integer_root(n: int, degree: int) -> int:
    """Floor of a nonnegative dyadic-degree radical."""
    while degree > 1:
        n = isqrt(n)
        degree //= 2
    return n


def _perfect(q: Q, degree: int):
    a = _integer_root(q.numerator, degree)
    b = _integer_root(q.denominator, degree)
    if a**degree == q.numerator and b**degree == q.denominator:
        return Q(a, b)
    return None


def stochastic(a: Q, b: Q, c: Q, degree: int) -> bool:
    """Whether a^(1/d)+b^(1/d) <= 1+c^(1/d) for dyadic d and inputs in (0,1]."""
    if degree <= 0 or degree & (degree - 1) or not all(0 < q <= 1 for q in (a, b, c)):
        raise ValueError("expected a power of two and positive powers at most one")
    if degree == 1:
        return a + b <= 1 + c
    if c >= min(a, b):
        return True
    if max(a, b) == 1:
        return False

    # Group proportional radicals before using interval bounds.
    terms = {}
    for x, sign in ((Q(1), 1), (c, 1), (a, -1), (b, -1)):
        for y in terms:
            ratio = _perfect(Q(x, y), degree)
            if ratio is not None:
                terms[y] += sign * ratio
                break
        else:
            terms[x] = Q(sign)
    if all(q >= 0 for q in terms.values()):
        return True
    if all(q <= 0 for q in terms.values()):
        return False

    # B times the signed sum is an algebraic integer of degree at most d^3.
    # Every conjugate has size at most 4B. A nonzero sum therefore has
    # magnitude at least 1/(B*(4B)^(d^3-1)) by the integer norm.
    B = lcm(a.denominator, b.denominator, c.denominator)
    bits = 8
    while True:
        scale = 1 << bits

        def lower(x):
            return _integer_root((x.numerator << (bits * degree)) // x.denominator, degree)

        estimate = scale + lower(c) - lower(a) - lower(b)
        if estimate >= 2:
            return True
        if estimate <= -1:
            return False
        if bits > 2 + (4 * B).bit_length() * degree**3:
            return True
        bits *= 2


@dataclass(frozen=True)
class Law:
    model: str
    strict: bool = False
    ctmc: bool = False

    def __post_init__(self):
        if self.model not in {"JC", "K2P", "K3P"}:
            raise ValueError("unknown channel model")

    def shape(self, a: Spectrum) -> bool:
        if self.model == "JC":
            return a[1] == a[2] == a[3]
        return self.model == "K3P" or a[1] == a[3]

    def accepts(self, a: Spectrum, degree: int = 1) -> bool:
        if len(a) != 4 or a[0] != 1 or not all(0 < x <= 1 for x in a):
            return False
        if self.strict and 1 in a[1:] or not self.shape(a):
            return False
        for h, j, k in ((1, 2, 3), (2, 1, 3), (3, 1, 2)):
            if self.ctmc:
                if a[j] * a[k] > a[h]:
                    return False
            elif not stochastic(a[j], a[k], a[h], degree):
                return False
        return True


def subset_sum(side: int, assignment: int) -> int:
    h = 0
    while side:
        i = (side & -side).bit_length() - 1
        h ^= (assignment >> (2 * i)) & 3
        side &= side - 1
    return h


def atom(side: int, value: int) -> int:
    return sum(value << (2 * i) for i in range(side.bit_length()) if (side >> i) & 1)


def atom_side(r: int):
    """Return the side for a nonconstant-zero one-color label, if present."""
    x = r
    mask = 0
    while x:
        i = ((x & -x).bit_length() - 1) // 2
        mask |= 1 << i
        x &= ~(3 << (2 * i))
    return mask if r and any(r == atom(mask, h) for h in (1, 2, 3)) else None


def walsh(values):
    """Return exp(N * W(log values)) by the multiplicative Walsh transform."""
    n = len(values)
    if not n or n & (n - 1) or values[0] != 1 or min(values) <= 0:
        raise ValueError("expected a positive normalized power-of-two table")
    out = list(map(Q, values))
    gap = 1
    while gap < n:
        for i in range(0, n, 2 * gap):
            for j in range(i, i + gap):
                a, b = out[j], out[j + gap]
                out[j], out[j + gap] = a * b, a / b
        gap *= 2
    return out


@dataclass(frozen=True)
class Block:
    """Switch rows index original edges. An empty mask means no contribution."""
    size: int
    ports: tuple[int, ...]
    probs: tuple[Q, ...]
    spectra: tuple[Spectrum, ...]
    rows: tuple[tuple[int, ...], ...]

    def table(self, n: int, law: Law, endpoints: bool):
        if self.size < 0 or len(self.ports) != n or any(i not in range(self.size)
                                                       for i in self.ports):
            raise ValueError("invalid port assignment")
        if any(not 0 <= p <= 1 or not endpoints and p in (0, 1) for p in self.probs):
            raise ValueError("invalid inheritance weight")
        if not all(law.accepts(a) for a in self.spectra):
            raise ValueError("inadmissible block channel")
        if len(self.rows) != 1 << len(self.probs):
            raise ValueError("expected a row per switch")
        out = [Q(0)] * 4**self.size
        for i, row in enumerate(self.rows):
            if len(row) != len(self.spectra) or any(s not in range(1 << self.size) for s in row):
                raise ValueError("invalid switch row")
            weight = prod(p if (i >> j) & 1 else 1 - p for j, p in enumerate(self.probs))
            for g in range(len(out)):
                out[g] += weight * prod(a[subset_sum(s, g)] for a, s in zip(self.spectra, row))
        return tuple(out)

    def lift(self, r: int):
        return sum(((r >> (2 * u)) & 3) << (2 * x) for x, u in enumerate(self.ports))


@dataclass(frozen=True)
class Signature:
    n: int
    degree: int
    terms: dict[int, Q]

    @classmethod
    def target(cls, n, table):
        if len(table) != 4**n:
            raise ValueError("wrong target table length")
        return cls(n, len(table), {r: a for r, a in enumerate(walsh(table)) if r and a != 1})

    def split(self, s: int, degree: int) -> Spectrum:
        """Recovered split spectrum raised coordinatewise to degree."""
        if degree % self.degree or not 0 < s < 1 << self.n:
            raise ValueError("incompatible exponent or split")
        return tuple(prod((self.terms.get(atom(s, d), Q(1))
                           for d in (1, 2, 3) if (d & h).bit_count() % 2), start=Q(1))
                     ** (-2 * (degree // self.degree)) for h in range(4))

    def tree(self, law: Law, anchor: int):
        """Return supported tree spectra, or None if no boundary tree exists."""
        if law.strict or self.n < 2 or anchor not in range(self.n):
            raise ValueError("expected a boundary law and an anchor among distinct taxa")
        sides = {atom_side(r) for r in self.terms}
        if None in sides or any((s >> anchor) & 1 for s in sides):
            return None
        if any(s & t and s & ~t and t & ~s for s, t in combinations(sides, 2)):
            return None
        spectra = {s: self.split(s, self.degree) for s in sides}
        if all(law.accepts(a, self.degree) for a in spectra.values()):
            return spectra
        return None


@dataclass(frozen=True)
class Model:
    n: int
    free: frozenset[int]
    blocks: tuple[Block, ...] = ()

    def signature(self, law: Law, endpoints: bool = False) -> Signature:
        if self.n < 0 or any(not 0 < s < 1 << self.n for s in self.free):
            raise ValueError("invalid taxon set or free split")
        degree = 4**max((b.size for b in self.blocks), default=0)
        terms = {}
        for b in self.blocks:
            table = b.table(self.n, law, endpoints)
            for d, power in enumerate(walsh(table)):
                r = b.lift(d)
                if r and power != 1:
                    terms[r] = terms.get(r, Q(1)) * power ** (degree // len(table))
        return Signature(self.n, degree, {r: x for r, x in terms.items() if x != 1})

    def explain(self, target: Signature, law: Law, endpoints: bool = False):
        """Return the forced free channels in powered form, or None."""
        base = self.signature(law, endpoints)
        test = match_signatures(base, self.free, target, frozenset(), law)
        return None if test is None else (test.degree, test.left)


@dataclass(frozen=True)
class Match:
    degree: int
    left: dict[int, Spectrum]
    right: dict[int, Spectrum]
    ratios: dict[int, Spectrum]


def match_signatures(u: Signature, sides, v: Signature, other, law: Law):
    if u.n != v.n:
        raise ValueError("taxon counts differ")
    degree = max(u.degree, v.degree)
    union = sides | other
    for r in u.terms.keys() | v.terms.keys():
        if atom_side(r) not in union:
            if (u.terms.get(r, Q(1)) ** (degree // u.degree) !=
                    v.terms.get(r, Q(1)) ** (degree // v.degree)):
                return None

    left, right, ratios = {}, {}, {}
    for s in union:
        rate = tuple(y / x for x, y in zip(u.split(s, degree), v.split(s, degree)))
        ratios[s] = rate
        if s in sides and s in other:
            if not law.shape(rate):
                return None
            lo, hi = min(rate), max(rate)
            epsilon = min(1 / (2**degree * hi), lo / hi**2)
            right[s] = (Q(1), epsilon, epsilon, epsilon)
            left[s] = tuple(x * y for x, y in zip(rate, right[s]))
        elif s in sides:
            left[s] = rate
        else:
            right[s] = tuple(1 / x for x in rate)
        if (s in sides and not law.accepts(left[s], degree) or
                s in other and not law.accepts(right[s], degree)):
            return None
    return Match(degree, left, right, ratios)


def intersect(left: Model, right: Model, law: Law, endpoints: bool = False):
    """Find free channels producing equality for the given internal parameters."""
    return match_signatures(left.signature(law, endpoints), left.free,
                            right.signature(law, endpoints), right.free, law)


def _peak_squared(r: Spectrum) -> Spectrum:
    """Squared continuous-time maximum, commuting with positive integer powers."""
    v = prod(r[1:])
    t = [min(Q(1), v / x**2) for x in r[1:]]
    return Q(1), t[1]*t[2], t[0]*t[2], t[0]*t[1]


def greatest_pair(r: Spectrum, law: Law):
    """For an unpowered rational ratio, return (degree, left, right) or None."""
    if law.strict:
        raise ValueError("a boundary law is required")
    if len(r) != 4 or r[0] != 1 or min(r) <= 0:
        raise ValueError("a positive normalized spectrum is required")
    if not law.shape(r):
        return None
    r = tuple(map(Q, r))
    inv = tuple(1/x for x in r)
    if law.ctmc:
        return 2, _peak_squared(r), _peak_squared(inv)
    if law.model == "K2P":
        p, q = r[1:3]
        y = min(Q(1), 1/q)
        x = min((1+y)/2, (1+q*y)/(2*p))
        return 1, (Q(1), p*x, q*y, p*x), (Q(1), x, y, x)
    if law.accepts(r):
        return 1, r, IDENTITY
    if law.accepts(inv):
        return 1, IDENTITY, inv
    return None


def greatest_ctmc(left: Model, right: Model, law: Law, endpoints: bool = False):
    """Greatest common Fourier signal in powered channel coordinates at fixed cores."""
    if not law.ctmc or law.strict:
        raise ValueError("a continuous-time boundary law is required")
    match = intersect(left, right, law, endpoints)
    if match is None:
        return None
    ratios = {s: tuple(x*x for x in r) for s, r in match.ratios.items()}
    a = {s: ratios[s] for s in left.free - right.free}
    b = {s: tuple(1/x for x in ratios[s]) for s in right.free - left.free}
    for s in left.free & right.free:
        r = match.ratios[s]
        a[s] = _peak_squared(r)
        b[s] = _peak_squared(tuple(1/x for x in r))
    return Match(2*match.degree, a, b, ratios)
