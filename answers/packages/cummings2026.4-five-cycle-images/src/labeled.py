"""Identify a labeled five-cycle from exact rational concordance factors."""

from itertools import combinations, permutations

import sympy as sp

from coordinates import CHERRIES, SWAP, u
from images import recover

LABELS = "ABCDE"


def permute(probabilities, order):
    """Read the vector in the order given by a permutation of ABCDE."""
    if sorted(order) != list(LABELS):
        raise ValueError("expected a permutation of ABCDE")
    mapping = dict(zip(LABELS, order))
    result = []
    for shape in CHERRIES:
        renamed = ["".join(sorted(mapping[x] for x in pair)) for pair in shape.split()]
        result.append(probabilities[CHERRIES.index(" ".join(sorted(renamed)))])
    return tuple(result)


def split(pair, labels):
    side = frozenset(pair)
    return frozenset((side, labels-side))


def marginal(probabilities, omit):
    """Suppress one gene leaf, summing displayed quartet mass by unordered split."""
    labels = frozenset(LABELS)-{omit}
    result = {}
    for s, p in zip(CHERRIES, probabilities):
        sides = {split(pair, labels) for pair in s.split() if omit not in pair}
        key, = sides
        result[key] = result.get(key, 0)+p
    return result


def semidirected(probabilities):
    """Recover the hybrid and a canonical order by quartet minimum comparisons."""
    minima = {}
    for label in LABELS:
        q = marginal(probabilities, label)
        lowest = min(q.values())
        minima[label] = {k for k, v in q.items() if v == lowest}
    hybrid = [h for h in LABELS if len(minima[h]) == 2]
    if len(hybrid) != 1:
        return None
    a, = hybrid
    rest = tuple(v for v in LABELS if v != a)
    orders = []
    for seq in permutations(rest):
        good = True
        for x, y, z in combinations(seq, 3):
            dropped, = set(rest)-{x, y, z}
            expected = split((a, y), frozenset((a, x, y, z)))
            if minima[dropped] != {expected}:
                good = False
                break
        if good:
            orders.append(seq)
    if len(orders) != 2 or orders[0] != orders[1][::-1]:
        return None
    return "".join((a, *min(orders)))


def barriers(p):
    """The contrast, excess, residual and central polynomials in one orientation."""
    s = 18*(p[9]-p[10])
    a = 3*p[9]-3*p[10]-3*p[14]+9*p[5]+6*p[7]+3*p[8]
    b = 3*(p[9]+p[14]+p[2]+p[5]+p[7])
    c = p[0]+2*p[12]+4*p[14]+2*p[2]-6*p[5]-p[7]-2*p[8]
    d = 3*p[9]-3*p[10]-3*p[14]+12*p[5]+6*p[7]
    f = 3*(p[12]+p[14]-p[5]-p[8])
    n = d-b*a
    t = (1-b)*c+n
    r = (1-b)*f+n
    delta = n*t**2-b*r**3
    excess = (s*(1-b)*t**6
              - b*(3*r*(t**2-r**2)*t**4+b**2*(a-d)*(t**6-r**6)))
    return s, excess, delta, d-b*(a+f)


def windows(p):
    """Return the roots that pass the strict polynomial separation tests."""
    signals = [barriers(p), barriers([p[u.index(SWAP[x])] for x in u])]
    candidates = []
    for (s, excess, delta, _), (i, j, k, h) in zip(signals, ((0, 1, 4, 5), (3, 2, 8, 7))):
        if s > 0 and excess > 0:
            candidates.append(i)
        if s < 0:
            candidates.append(j)
        if s > 0 and delta < 0:
            candidates.append(k)
        if s > 0 and delta > 0:
            candidates.append(h)
    if all(row[3] > 0 for row in signals):
        candidates.append(6)
    return tuple(candidates)


def recover_labeled(probabilities):
    """Return (order, archive index, physical parameters) or None.

    The normalized order begins at the hybrid and uses the lexicographically
    smaller traversal. Visible variable names refer to the normalized order.
    """
    values = tuple(probabilities)
    if len(values) != 15:
        raise ValueError("expected fifteen probabilities in Table 1 order")
    if any(isinstance(x, (float, sp.Float)) for x in values):
        raise TypeError("expected exact rational probabilities")
    p = tuple(map(sp.Rational, values))
    if min(p) <= 0 or sum(p) != 1:
        return None
    order = semidirected(p)
    if order is None:
        return None
    oriented = permute(p, order)
    choices = windows(oriented)
    if len(choices) != 1:
        return None
    j, = choices
    parameters = recover(j, oriented)
    if parameters is None:
        return None
    return order, j, parameters
