"""Derive transversal CFs by enumerating Kingman mergers on the displayed trees."""

from collections import defaultdict
from functools import cache
from itertools import combinations
from math import comb

import sympy as sp

# Nonpendant edges in the order of the archived fiveCycleGraphs.m2 lists.
EDGES = (
    ((-1,1),(1,0),(1,2),(2,3),(3,4),(4,0)),
    ((-1,2),(2,1),(2,3),(1,0),(3,4),(4,0)),
    ((-1,3),(3,4),(3,2),(4,0),(2,1),(1,0)),
    ((-1,4),(4,3),(4,0),(3,2),(2,1),(1,0)),
    ((-1,0),(-1,1),(1,2),(2,3),(3,4),(4,0)),
    ((-1,1),(-1,2),(1,0),(2,3),(3,4),(4,0)),
    ((-1,2),(-1,3),(2,1),(3,4),(4,0),(1,0)),
    ((-1,4),(-1,3),(4,0),(3,2),(2,1),(1,0)),
    ((-1,4),(-1,0),(4,3),(3,2),(2,1),(1,0)),
)


TAXA = "ABCDE"
CHERRIES = ("AB DE", "AB CE", "AB CD", "AC DE", "AC BE", "AC BD",
            "AD CE", "AD BE", "AD BC", "AE CD", "AE BD", "AE BC",
            "BC DE", "BD CE", "BE CD")
X = sp.symbols("x_0:7")
T = sp.Symbol("t_1")


@cache
def exit_masses(k, x):
    """Resolve the pure death chain into powers of x = exp(-length)."""
    rate = comb(k, 2)
    coefficients = {rate: sp.S.One}
    result = {k: x**rate}
    for j in reversed(range(1, k)):
        lower = comb(j, 2)
        coefficients = {a: v*rate/(lower-a) for a, v in coefficients.items()}
        coefficients[lower] = -sum(coefficients.values())
        result[j] = sum(v*x**a for a, v in coefficients.items())
        rate = lower
    return result


def merge(state):
    lineages, cherries = state
    for a, b in combinations(lineages, 2):
        rest = lineages - {a, b}
        clade = a | b
        other = 31 ^ clade
        more = {v for v in (clade, other) if v.bit_count() == 2}
        yield rest | {clade}, cherries | more


def above(distribution, x):
    result = defaultdict(int)
    for initial, mass in distribution.items():
        k = len(initial[0])
        exits = exit_masses(k, x)
        layer = {initial: mass}
        for j in reversed(range(1, k+1)):
            following = defaultdict(int)
            for state, value in layer.items():
                result[state] += exits[j]*value
                for successor in merge(state):
                    following[successor] += value/comb(j, 2)
            layer = following
    return {key: value for key, value in result.items() if value}


def displayed(index, parent):
    tree = defaultdict(list)
    for i, (a, b) in enumerate(EDGES[index], 1):
        if b != 0 or a == parent:
            tree[a].append((b, X[i]))

    def visit(v):
        leaf = index+1 if v == -1 and index < 4 else v
        present = leaf != -1 and not (index < 4 and v == index+1)
        leaves = frozenset({1 << leaf}) if present else frozenset()
        out = {(leaves, frozenset()): sp.S.One}
        for child, x in tree[v]:
            child_out = above(visit(child), x)
            joint = defaultdict(int)
            for (a, c), m in out.items():
                for (b, d), n in child_out.items():
                    assert not a.intersection(b)
                    joint[a | b, c | d] += m*n
            out = joint
        return out

    totals = defaultdict(int)
    for (lineages, cherries), mass in above(visit(-1), sp.S.Zero).items():
        assert lineages == {31} and len(cherries) == 2
        totals[cherries] += mass
    index_pairs = [frozenset(sum(1 << TAXA.index(x) for x in pair)
                            for pair in name.split()) for name in CHERRIES]
    assert set(totals) == set(index_pairs)
    return [sp.expand(totals[h]) for h in index_pairs]


def quintet(index):
    p, q = sorted(a for a, b in EDGES[index] if b == 0)
    left, right = displayed(index, p), displayed(index, q)
    return tuple(sp.expand(T*a+(1-T)*b) for a, b in zip(left, right))


def check(maps):
    """Test each archived probability against the independent merger calculation."""
    for i in range(9):
        u = quintet(i)
        assert sp.expand(sum(u)-1) == 0
        assert all(sp.expand(a-b) == 0 for a, b in zip(u, maps[i]))
    print("PASS Kingman polynomials against every archived row")
