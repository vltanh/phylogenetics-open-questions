"""Exact finite-template scoring for oriented interval anchors."""

from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations_with_replacement, groupby
from math import comb


# Entries are (zero-based source-piece index, direction in that piece).
LAYOUTS = {
    "collinear": ((0, 1),),
    "inversion": ((0, 1), (1, -1), (2, 1)),
    "left_moves_right": ((0, 1), (2, 1), (1, 1), (3, 1)),
    "right_moves_left": ((0, 1), (2, 1), (1, 1), (3, 1)),
    "left_inverted_move": ((0, 1), (2, 1), (1, -1), (3, 1)),
    "right_inverted_move": ((0, 1), (2, -1), (1, 1), (3, 1)),
}


@dataclass(frozen=True)
class Anchor:
    x0: int
    x1: int
    y0: int
    y1: int
    direction: int
    score: int = 1
    factor: Fraction = Fraction(2)

    def __post_init__(self):
        if not (0 <= self.x0 < self.x1 and 0 <= self.y0 < self.y1 and
                self.x1-self.x0 == self.y1-self.y0 and self.direction in (-1, 1) and
                self.factor >= 0):
            raise ValueError("expected equal-length positive oriented intervals and nonnegative factor")


def template_pieces(n, kind, cuts):
    layout = LAYOUTS[kind]
    cuts = tuple(cuts)
    if len(cuts) != len(layout)-1 or not all(0 <= x <= n for x in cuts) or any(
        a >= b for a, b in zip(cuts, cuts[1:])
    ):
        raise ValueError("template has invalid cuts")
    ends = (0, *cuts, n)
    out = []
    start = 0
    for i, direction in layout:
        a, b = ends[i:i+2]
        out.append((a, b, start, direction))
        start += b-a
    return tuple(out)


def image(pieces, anchor):
    for a, b, origin, direction in pieces:
        if a <= anchor.x0 and anchor.x1 <= b and direction == anchor.direction:
            if direction == 1:
                return origin + anchor.x0-a, origin + anchor.x1-a
            return origin + b-anchor.x1, origin + b-anchor.x0
    return None


@dataclass(frozen=True)
class ChainScore:
    best: int
    chain: tuple
    mass: Fraction


def chain_score(pieces, anchors):
    """Find one optimum and sum all chain products, including the empty chain."""
    records = []
    for source, anchor in enumerate(anchors):
        interval = image(pieces, anchor)
        if interval is not None:
            records.append((source, anchor, interval))
    y_ends = sorted({a.y1 for _, a, _ in records})
    scores = [(0, None)] * (len(y_ends)+1)
    masses = [Fraction(0)] * (len(y_ends)+1)

    def prefix(right):
        best, mass = (0, None), Fraction(0)
        while right:
            if scores[right][0] > best[0]:
                best = scores[right]
            mass += masses[right]
            right -= right & -right
        return best, mass

    def insert(at, best, mass):
        while at < len(scores):
            if best[0] > scores[at][0]:
                scores[at] = best
            masses[at] += mass
            at += at & -at

    # End events (kind 0) precede starts at the same coordinate.
    events = sorted((x, kind, i) for i, (_, _, (left, right)) in enumerate(records)
                    for x, kind in ((left, 1), (right, 0)))
    value, mass, parent = {}, {}, {}
    for _, kind, i in events:
        _, a, _ = records[i]
        if kind == 1:
            (pre, j), previous_mass = prefix(bisect_right(y_ends, a.y0))
            value[i], parent[i] = pre+a.score, j
            mass[i] = a.factor*(1+previous_mass)
        else:
            insert(1+bisect_left(y_ends, a.y1), (value[i], i), mass[i])
    (best, i), total = prefix(len(y_ends))
    chain = []
    while i is not None:
        chain.append(records[i][0])
        i = parent[i]
    return ChainScore(best, tuple(reversed(chain)), 1+total)


@dataclass(frozen=True)
class Hypothesis:
    label: str
    kind: str
    cuts: tuple
    penalty: Fraction = Fraction(0)
    prior: Fraction = Fraction(1)


def score_hypotheses(n, anchors, hypotheses):
    """Return the best penalized chain and normalized mechanism masses."""
    anchors = tuple(anchors)
    top = None
    by_label = {}
    for h in hypotheses:
        if h.prior < 0:
            raise ValueError("prior masses must be nonnegative")
        fits = chain_score(template_pieces(n, h.kind, h.cuts), anchors)
        value = fits.best - h.penalty
        if top is None or value > top[0]:
            top = value, h, fits.chain
        by_label[h.label] = by_label.get(h.label, 0) + h.prior*fits.mass
    total = sum(by_label.values())
    if not total:
        raise ValueError("at least one hypothesis must have positive mass")
    return top, {key: value/total for key, value in by_label.items()}


def cut_cells(n, anchors):
    """Inclusive integer intervals between marked endpoints, plus singletons."""
    endpoints = sorted({0, n, *(x for a in anchors for x in (a.x0, a.x1))})
    if endpoints[0] != 0 or endpoints[-1] != n:
        raise ValueError("source anchors lie outside the supplied chromosome")
    cells = []
    for x in endpoints:
        if cells and x > cells[-1][1]+1:
            cells.append((cells[-1][1]+1, x-1))
        cells.append((x, x))
    return tuple(cells)


def cell_representatives(cells, count):
    """Complement a cut-cell tuple by its first coordinates and exact multiplicity."""
    for names in combinations_with_replacement(range(len(cells)), count):
        representative = []
        multiplicity = 1
        for cell, group in groupby(names):
            lo, hi = cells[cell]
            size = sum(1 for _ in group)
            if size > hi-lo+1:
                break
            representative.extend(range(lo, lo+size))
            multiplicity *= comb(hi-lo+1, size)
        else:
            yield tuple(representative), multiplicity


def profile_kind(n, kind, anchors):
    """For one event label, uniform on valid distinct cut tuples, return max and mean mass."""
    anchors = tuple(anchors)
    cells = cut_cells(n, anchors)
    k = len(LAYOUTS[kind])-1
    total, count = Fraction(0), 0
    best = None
    for cuts, multiplicity in cell_representatives(cells, k):
        result = chain_score(template_pieces(n, kind, cuts), anchors)
        total += result.mass*multiplicity
        count += multiplicity
        if best is None or result.best > best[0].best:
            best = result, cuts
    return None if best is None else (*best, total/count)


def fit_inversion(n, anchors):
    """Return (centre doubled, least left cut, greatest left cut), or None."""
    anchors = tuple(anchors)
    if any(max(a.x1, a.y1) > n for a in anchors):
        return None
    reversed_anchors = [a for a in anchors if a.direction == -1]
    if not reversed_anchors:
        raise ValueError("the inversion diagnostic requires a reversed anchor")
    centres = {a.x0+a.y1 for a in reversed_anchors}
    if len(centres) != 1:
        return None
    centre, = centres
    left = min(a.x0 for a in reversed_anchors)
    right = max(a.x1 for a in reversed_anchors)
    lower, upper = 0, n
    for a in anchors:
        if a.direction == -1:
            continue
        if (a.x0, a.x1) != (a.y0, a.y1):
            return None
        if a.x1 <= left:
            lower = max(lower, a.x1)
        elif a.x0 >= right:
            upper = min(upper, a.x0)
        else:
            return None
    lo, hi = max(lower, centre-upper), min(left, centre-right)
    return (centre, lo, hi) if lo <= hi else None


def fit_swap(n, anchors):
    """Return (left length, right length, least start, greatest start), or None."""
    anchors = tuple(anchors)
    if any(a.direction != 1 or max(a.x1, a.y1) > n for a in anchors):
        return None
    rightward = [a for a in anchors if a.y0 > a.x0]
    leftward = [a for a in anchors if a.y0 < a.x0]
    if not (rightward and leftward):
        raise ValueError("the swap diagnostic needs anchors moving in both directions")
    alpha = leftward[0].x0-leftward[0].y0
    beta = rightward[0].y0-rightward[0].x0
    if any(a.x0-a.y0 != alpha for a in leftward) or any(
        a.y0-a.x0 != beta for a in rightward
    ):
        return None
    span = alpha+beta
    lo, hi = 0, n-span
    for a in rightward:
        lo, hi = max(lo, a.x1-alpha), min(hi, a.x0)
    for a in leftward:
        lo, hi = max(lo, a.x1-span), min(hi, a.x0-alpha)
    left = min(a.x0 for a in (*leftward, *rightward))
    right = max(a.x1 for a in (*leftward, *rightward))
    for a in anchors:
        if a.x0 != a.y0:
            continue
        if a.x1 <= left:
            lo = max(lo, a.x1)
        elif a.x0 >= right:
            hi = min(hi, a.x0-span)
        else:
            return None
    return (alpha, beta, lo, hi) if lo <= hi else None
