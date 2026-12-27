"""Exact rooted gene-tree laws for a gall and adaptive arm recovery."""

from fractions import Fraction
from itertools import combinations


def _pair(x, y):
    return frozenset((x, y))


def _resolution(triple, excess):
    low = (1 - sum(excess.values(), Fraction(0))) / 3
    return {_pair(x, y): low + excess.get(_pair(x, y), 0)
            for x, y in combinations(triple, 2)}


def gall_law(h, left, right, q, depth):
    """A query function for rooted triple laws with rational parameters.

    q is the probability of the first arm. depth[i] is 1 - exp(-t_i).
    """
    labels = (h,) + tuple(left) + tuple(right)
    if len(set(labels)) != len(labels) or not 0 < q < 1:
        raise ValueError("distinct ports and a probability in (0, 1) are required")
    q = Fraction(q)
    arm = {x: bit for bit, side in enumerate((left, right)) for x in side}
    levels = {x: Fraction(depth[x]) for x in arm}
    for side in (left, right):
        values = [Fraction(0)] + [levels[x] for x in side] + [Fraction(1)]
        if any(a >= b for a, b in zip(values, values[1:])):
            raise ValueError("depths must increase strictly along an arm")

    def query(a, b, c):
        trio = (a, b, c)
        if len(set(trio)) != 3 or not set(trio) <= set(labels):
            raise ValueError("expected a triple of distinct gall labels")
        if h in trio:
            # Conditional on a route, identify the pair sharing a population
            # before all three lineages first meet.
            x, y = sorted((i for i in trio if i != h), key=levels.get)
            route = q if arm[x] == 0 else 1-q
            u, v = levels[x], levels[y]
            if arm[x] == arm[y]:
                return _resolution(trio, {_pair(h, y): route * (v-u)/(1-u),
                                        _pair(x, y): (1-route)*u})
            return _resolution(trio, {_pair(h, x): route*u,
                                    _pair(h, y): (1-route)*v})
        if len({arm[i] for i in trio}) == 1:
            x, y, z = sorted(trio, key=levels.get)
            gain = (levels[y] - levels[x])/(1-levels[x])
            return _resolution(trio, {_pair(y, z): gain})
        (x, y), = ((i, j) for i, j in combinations(trio, 2) if arm[i] == arm[j])
        return _resolution(trio, {_pair(x, y): min(levels[x], levels[y])})

    return query


def _strict(p):
    return sum(x == min(p.values()) for x in p.values()) == 1


def read_pivot(labels, h, x, law):
    """Recover the gall with a specified hybrid and ordinary pivot."""
    early, late, across = [], [], []
    for y in labels:
        if y in (h, x):
            continue
        p = law(h, x, y)
        if not _strict(p):
            raise ValueError("the supplied pivot law has no strict minimum")
        a, b, c = p[_pair(h, x)], p[_pair(h, y)], p[_pair(x, y)]
        if b < min(a, c):
            early.append((c-b, y))
        elif a < min(b, c):
            late.append((b-a, y))
        else:
            across.append((b-c, y))

    def arm(values):
        ordered = sorted(values, key=lambda t: t[0])
        if any(a[0] == b[0] for a, b in zip(ordered, ordered[1:])):
            raise ValueError("tied signal in a single zone")
        return tuple(x for _, x in ordered)

    return h, arm(early) + (x,) + arm(late), arm(across)


def infer_gall(labels, law):
    """Identify an unknown hybrid and its arms using adaptive queries."""
    if len(labels) < 4 or len(labels) != len(set(labels)):
        raise ValueError("at least four distinct labels are required")
    p, q, *rest = labels
    hits = [y for y in rest if _strict(law(p, q, y))]
    if len(hits) == 1:
        return read_pivot(labels, hits[0], p, law)
    if len(hits) != len(rest):
        raise ValueError("inconsistent strict-minimum pattern")
    if _strict(law(p, rest[0], rest[1])):
        return read_pivot(labels, p, q, law)
    return read_pivot(labels, q, p, law)
