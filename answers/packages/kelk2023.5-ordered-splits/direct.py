"""Direct cut enumeration and tests for the general tree algorithm."""
from functools import cache
from itertools import combinations, product
from math import inf
from random import Random

from trees import parse
from solve import choose, minimum, one_cut, separate, shorten


@cache
def rooted(xs):
    if len(xs) == 1:
        return (xs[0],)
    out = []
    for j in range(1, len(xs)):
        for left in combinations(xs[1:], j-1):
            a = (xs[0],) + left
            b = tuple(x for x in xs if x not in a)
            out.extend(product(rooted(a), rooted(b)))
    return tuple(out)


def trees(n):
    return [parse((0, side)) for side in rooted(tuple(range(1, n)))]


def forests(t):
    """Index every edge-cut partition by its induced unrooted quartets."""
    quartets = {}
    for four in combinations(t.leaves, 4):
        block = frozenset(four)
        quartets[block] = next(frozenset(s & block) for s in t.sides
                               if four[0] in s and len(s & block) == 2)
    out = {}
    for j in range(len(t.leaves)-2):
        for cuts in combinations(t.edges(), j):
            cells = {}
            for x in t.leaves:
                cells.setdefault(tuple(x in cut for cut in cuts), set()).add(x)
            if len(cells) == j+1:
                blocks = frozenset(map(frozenset, cells.values()))
                signature = frozenset((q, side) for q, side in quartets.items()
                                      if any(q <= b for b in blocks))
                out[blocks, signature] = j
    return out


def test_pair(t, u, left, right):
    score = min(left[z] for z in left if z in right)
    assert minimum(t, u, score) == score, (t, u, score)
    assert minimum(u, t, score-1) == inf
    return score
