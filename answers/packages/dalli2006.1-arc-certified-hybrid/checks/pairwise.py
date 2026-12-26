"""Exact PMcomp objective over supplied rational base-pair probabilities."""

from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import lcm
from types import MappingProxyType


@dataclass(frozen=True)
class Row:
    sequence: str
    pairs: Mapping[tuple[int, int], Fraction]

    def __post_init__(self):
        probabilities = {}
        balance = [Fraction(0) for _ in self.sequence]
        for (i, j), value in self.pairs.items():
            p = Fraction(value)
            if not (0 <= i < j < len(self.sequence) and 0 <= p <= 1):
                raise ValueError("base-pair probabilities need ordered distinct positions and mass in [0, 1]")
            if not p:
                continue
            probabilities[i, j] = p
            balance[i] += p
            balance[j] += p
        if any(x > 1 for x in balance):
            raise ValueError("paired mass exceeds one at a residue")
        object.__setattr__(self, "pairs", MappingProxyType(probabilities))

    def condensed(self):
        right = [Fraction(0) for _ in self.sequence]
        left = [Fraction(0) for _ in self.sequence]
        for (i, j), p in self.pairs.items():
            right[i] += p
            left[j] += p
        return tuple((r, l, 1-r-l) for r, l in zip(right, left))


@dataclass(frozen=True)
class PairTrace:
    factor: Fraction
    scale: int
    matches: tuple
    arcs: tuple


def align_pair(a, b, *, threshold=Fraction(1, 16), gap=-1, minimum_loop=3,
               unpaired=None, arc_substitution=None):
    """Optimize the binary-log PMcomp score on all available interval arcs."""
    pmin = Fraction(threshold)
    gap = Fraction(gap)
    if not 0 < pmin <= 1 or gap > 0 or minimum_loop < 0:
        raise ValueError("invalid pair-score parameters")
    unpaired = {key: Fraction(value) for key, value in (unpaired or {}).items()}
    tau = {key: Fraction(value) for key, value in (arc_substitution or {}).items()}
    scale = lcm(gap.denominator, *(x.denominator for x in (*unpaired.values(), *tau.values())))

    def power(score):
        return Fraction(2) ** int(scale * score)

    gap_factor = power(gap)
    tails = []
    for row in (a, b):
        by_left = [[] for _ in row.sequence]
        for (i, j), probability in sorted(row.pairs.items()):
            if j - i - 1 >= minimum_loop:
                by_left[i].append((j, (probability / pmin) ** scale))
        tails.append(by_left)

    @lru_cache(maxsize=None)
    def value(i, j, k, l):
        if i == j or k == l:
            return gap_factor ** ((j-i)+(l-k)), ()
        x, y = a.sequence[i], b.sequence[k]
        best = (value(i+1,j,k+1,l)[0] * power(unpaired.get((x,y), 0)), (2,))
        for child, move in (((i+1,j,k,l), (0,)), ((i,j,k+1,l), (1,))):
            penalty = gap_factor * value(*child)[0]
            if penalty > best[0]:
                best = penalty, move
        for h, p in tails[0][i]:
            if h >= j:
                break
            for q, r in tails[1][k]:
                if q >= l:
                    break
                arc = p*r*power(tau.get((x,a.sequence[h],y,b.sequence[q]), 0))
                whole = arc * value(i+1,h,k+1,q)[0] * value(h+1,j,q+1,l)[0]
                if whole > best[0]:
                    best = whole, (3,h,q)
        return best

    state = (0, len(a.sequence), 0, len(b.sequence))
    result = value(*state)[0]
    matches = []
    arcs = []

    def trace(i, j, k, l):
        move = value(i,j,k,l)[1]
        if not move:
            return
        if move[0] == 0:
            trace(i+1,j,k,l)
        elif move[0] == 1:
            trace(i,j,k+1,l)
        elif move[0] == 2:
            matches.append((i,k))
            trace(i+1,j,k+1,l)
        else:
            _, h, q = move
            arcs.append((i,h,k,q))
            matches.append((i,k))
            trace(i+1,h,k+1,q)
            matches.append((h,q))
            trace(h+1,j,q+1,l)

    trace(*state)
    return PairTrace(result, scale, tuple(matches), tuple(arcs))
