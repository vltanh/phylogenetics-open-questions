"""Conservative topology calls from rational quintet frequencies and an error radius."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, permutations

from labeled import LABELS, barriers, marginal, permute, split


@dataclass(frozen=True)
class Interval:
    lo: Fraction
    hi: Fraction

    def __add__(self, value):
        if isinstance(value, Interval):
            return Interval(self.lo + value.lo, self.hi + value.hi)
        return Interval(self.lo + value, self.hi + value)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, value):
        return self + (-value)

    def __rsub__(self, value):
        return (-self) + value

    def __mul__(self, value):
        if isinstance(value, Interval):
            ends = (self.lo*value.lo, self.lo*value.hi, self.hi*value.lo, self.hi*value.hi)
        else:
            ends = (self.lo*value, self.hi*value)
        return Interval(min(ends), max(ends))

    __rmul__ = __mul__

    def __pow__(self, exponent):
        if not isinstance(exponent, int) or exponent < 0:
            raise ValueError("expected a nonnegative integer exponent")
        result = Interval(Fraction(1), Fraction(1))
        for _ in range(exponent):
            result = result * self
        return result


def root_candidates(values):
    """Roots whose full list of strict separation signs holds throughout the box."""
    left = barriers(values)
    right = barriers(permute(values, "AEDCB"))
    for (s, w, delta, _), (i, j, k, h) in zip((left, right), ((0, 1, 4, 5), (3, 2, 8, 7))):
        if s.lo > 0 and w.lo > 0:
            yield i
        if s.hi < 0:
            yield j
        if s.lo > 0 and delta.hi < 0:
            yield k
        if s.lo > 0 and delta.lo > 0:
            yield h
    if left[3].lo > 0 and right[3].lo > 0:
        yield 6


def certify_topology(frequencies, radius):
    """Return the unique certified (canonical order, root index), or None.

    The true CFs must lie in an interior five-cycle image and be within
    the stated coordinatewise radius. This does not test model membership.
    """
    values = tuple(frequencies)
    if any(isinstance(x, float) or getattr(x, "is_Float", False) for x in (*values, radius)):
        raise TypeError("use rational frequencies and radius")
    p = tuple(map(Fraction, values))
    r = Fraction(radius)
    if len(p) != 15 or min(p) < 0 or sum(p) != 1 or r < 0:
        raise ValueError("expected a probability vector and nonnegative radius")
    margins = {a: marginal(p, a) for a in LABELS}
    certified = []
    for a, *seq in permutations(LABELS):
        if seq[0] > seq[-1]:
            continue
        for x, y, z in combinations(seq, 3):
            omitted, = set(seq) - {x, y, z}
            q = margins[omitted]
            crossing = split((a, y), frozenset((a, x, y, z)))
            if min(v for k, v in q.items() if k != crossing) <= q[crossing] + 10*r:
                break
        else:
            order = a + "".join(seq)
            box = tuple(Interval(v-r, v+r) for v in permute(p, order))
            certified.extend((order, j) for j in root_candidates(box))
    return certified[0] if len(certified) == 1 else None
