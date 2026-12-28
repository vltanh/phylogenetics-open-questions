"""Derive transversal CFs by enumerating Kingman mergers on the displayed trees."""

from collections import defaultdict
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path
import sys

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from transversal import coordinates, reflect, root_response
from replay_quintets import EDGES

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


def factored(index, probabilities):
    """Compare with the paper's reduced table, including the reversed orientation."""
    flip = index in (2, 3, 7, 8)
    u = (0, *probabilities)
    if flip:
        u = reflect(u)
    assert sp.expand(sum(u) - 1) == 0
    assert sp.expand(coordinates(reflect(u))[0]) == 0
    i = {2: 1, 3: 0, 7: 5, 8: 4}.get(index, index)
    s, a, b, c, d, f, k, g, w = coordinates(u)
    t = 1-T if index in (2, 3, 7) else T
    y = (1-t)*X[5]
    if i == 6:
        assert sp.expand(s) == 0
        return
    if i == 1:
        v = X[3]*(t*X[2]+X[3]**2*y)
        assert sp.expand(g-v) == 0
        assert sp.expand(s-(X[1]**6-1)*v) == 0
        assert sp.expand(w-X[1]**6*v) == 0
        return
    assert sp.expand(b-X[4]) == 0
    b = X[4]
    if i == 0:
        x = X[2] if flip else X[3]
        z = X[1]**6
        n, r = b*t*x**3, x
        v = b*(3*t*x*(1-x**2)+t*x**3*(1-z)+b**2*y*(1-z*x**6))
        assert sp.expand(k-z*b*x**3*(t+b**2*x**3*y)) == 0
    elif i == 4:
        x = X[3]
        z = (X[1] if flip else X[2])**6
        n, r = b*t*x**3*(z+2)/3, x
        v = b*(3*t*x*(1-x**2)+b**2*y*(1-x**6))
    else:
        assert i == 5
        x, z = X[2], X[1]
        n, r = b*t*z*x**3, z*x
        v = b*(3*t*z*x*(1-x**2)+b**2*y*(1-x**6))
    assert all(sp.expand(lhs-rhs) == 0 for lhs, rhs in
               zip((s, a, c, d, f), (v, n+y, t-n, n+b*y, t*r-n)))


def check(maps=None):
    for i in range(9):
        u = quintet(i)
        factored(i, u)
        if maps is not None:
            assert all(sp.expand(a-b) == 0 for a, b in zip(u, maps[i]))
        for values in (dict.fromkeys((*X, T), sp.Rational(1, 2)),
                       {x: sp.Rational(j+1, j+3) for j, x in enumerate((*X, T))}):
            result = root_response(a.subs(values) for a in u)
            assert result == (i, values[X[1]]**6 if i < 4 else None)
    print("PASS Kingman polynomials, contrast table and exact decoder")


if __name__ == "__main__":
    check()
