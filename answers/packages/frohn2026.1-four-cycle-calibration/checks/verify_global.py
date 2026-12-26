#!/usr/bin/env python3
"""Exercise DNA dyadic closure against finite displayed-tree pruning."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
import json
from math import log
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
import dna_dc as dc


def kernel(model, index):
    if model == "JC":
        rho = index
        return ((1 + 3*rho)/4,) + ((1-rho)/4,)*3
    rates = (1, 1, 3) if model == "K2P" else (1, 2, 3)
    i = index % 3 if model == "K3P" else 0
    u = tuple(F(x, 32) for x in rates[i:] + rates[:i])
    return (1 - sum(u), *u)


def pruning(n, edges, q, frequencies):
    """Marginalize by conditioning on each vertex state of the displayed tree."""
    adj = {}
    for u, v, w in edges:
        adj.setdefault(u, []).append((v, w))
        adj.setdefault(v, []).append((u, w))
    characters = dict(zip(q, frequencies))

    def subtree(v, parent):
        s = characters.get(v, 0)
        f = [(-1)**((x & s).bit_count()) for x in range(4)]
        for u, w in adj[v]:
            if u == parent:
                continue
            h = subtree(u, v)
            if h == [1]*4:
                continue
            f = [t * sum(w[i ^ j]*h[j] for j in range(4)) for i, t in enumerate(f)]
        return f

    return F(sum(subtree(n, None)), 4)


def display(q, edges):
    """Find the quartet split using ordinary unweighted graph distances."""
    adj = {}
    for u, v, _ in edges:
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)

    def dist(u, v, prev=None):
        if u == v:
            return 0
        return 1 + min((dist(x, v, u) for x in adj[u] if x != prev), default=10**6)
    values = {}
    for v in q[1:]:
        a, b = [x for x in q if x not in (v, q[0])]
        values[dc.pairing(q[0], v, a, b)] = dist(q[0], v) + dist(a, b)
    assert len(set(values.values())) == 2
    return min(values, key=values.get)


def compute_tables(n, fixed, switches):
    """Enumerate independent choices of the deleted edge, then prune directly."""
    trees = []
    for choices in product(*switches):
        p = F(1)
        edges = list(fixed)
        for weight, edge in choices:
            p *= weight
            edges.append(edge)
        trees.append((p, edges))
    assert sum(p for p, _ in trees) == 1
    tables, profiles = {}, {}
    for q in combinations(range(n), 4):
        choices = {display(q, edges) for _, edges in trees}
        assert 1 <= len(choices) <= 2
        allpairs = {dc.pairing(q[0], x, *(v for v in q[1:] if v != x)) for x in q[1:]}
        profiles[q] = ("bridge", next(iter(choices))) if len(choices) == 1 else (
            "cycle", next(iter(allpairs - choices)))
        Q = {s: sum(p * pruning(n, edges, q, s) for p, edges in trees) for s in dc.BALANCED}
        assert 0 < min(Q.values()) <= Q[(0,)*4] == 1
        assert dc.classify(Q, q, 1e-10) == profiles[q]
        tables[q] = Q
    result = dc.scan(n, tables, 1e-10)
    assert result and result[1] == profiles
    return tables, profiles, result[0]


def triangle():
    w = lambda a, b: kernel("JC", F(a, b))
    fixed = [(4, 0, w(4, 5)), (5, 1, w(4, 5)), (4, 5, w(1, 64)),
             (6, 7, w(1, 4)), (7, 2, w(1, 10)), (7, 3, w(1, 10))]
    switches = [[(F(1, 2), (i, 6, w(64, 65))) for i in (4, 5)]]
    q = (0, 1, 2, 3)
    Q = compute_tables(4, fixed, switches)[0][q]
    assert all(Q[s] == F(1, 100) for s in dc.BALANCED if s.count(0) == 2)
    assert Q[1, 1, 1, 1] == F(1, 10000)
    for perm in permutations(q):
        M = {s: Q[tuple(s[perm[i]] for i in q)] for s in dc.BALANCED}
        assert dc.classify(M, q, 1e-10) == dc.bridge(*perm)
    Flog = {s: log(x) for s, x in Q.items()}
    ans = max(map(abs, dc.mixed_values(Flog, q, dc.pairing(0, 2, 1, 3))))
    assert ans > 1
    return round(ans, 8)


def two_triangles():
    f = [(4, 0), (5, 1), (4, 5), (6, 7), (7, 8), (8, 2), (9, 3)]
    fixed = [(u, v, kernel("K3P", i)) for i, (u, v) in enumerate(f)]
    switches = [[(F(1, 3), (a, c, kernel("K3P", 1))), (F(2, 3), (b, c, kernel("K3P", 2)))]
                for a, b, c in [(4, 5, 6), (7, 8, 9)]]
    q = (0, 1, 2, 3)
    Q = compute_tables(4, fixed, switches)[0][q]
    Flog = {s: log(x) for s, x in Q.items()}
    values = dc.mixed_values(Flog, q, dc.pairing(0, 2, 1, 3))
    assert max(map(abs, values)) > 0.01
    proposed = dc.pairing(0, 2, 1, 3)
    orders = [p for p in permutations(q) if dc.cycle(*p)[1] == proposed]
    start = 12 * orders.index((2, 3, 0, 1)) + 6
    flipped = list(dc.mixed_values(Flog, q, proposed))[start:start+6]
    assert max(map(abs, flipped)) > 0.01


def linked_cycles(model):
    f = [(7, 0), (8, 1), (9, 2), (10, 3), (13, 4), (14, 5), (15, 6),
         (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (12, 15)]
    fixed = [(u, v, kernel(model, i)) for i, (u, v) in enumerate(f)]
    switches = [[(F(1, 4), (a, c, kernel(model, 1))), (F(3, 4), (b, c, kernel(model, 2)))]
                for a, b, c in [(8, 11, 7), (13, 15, 14)]]
    tables, profiles, (clusters, loops) = compute_tables(7, fixed, switches)
    reps = {dc.bridge(3, 0, 4, 6), dc.bridge(1, 2, 3, 4), dc.cycle(0, 1, 2, 3),
            dc.cycle(0, 2, 3, 4), dc.cycle(0, 4, 5, 6)}
    assert dc.dyadic(7, reps) == profiles
    empty = {e: 0.0 for e in dc.BALANCED}
    partial = {q: Q if profiles[q] in reps else empty for q, Q in tables.items()}
    assert dc.scan(7, partial, 1e-10)[1] == profiles
    left, right = frozenset(range(1, 7)), frozenset(range(4, 7))
    assert clusters == {left, right} | {frozenset({i}) for i in range(1, 7)}
    assert loops[left] == (({0}, {1}, {2}, {3}, right), {0})
    assert loops[right] == (({0, 1, 2, 3}, {4}, {5}, {6}), None)
    return round(float(min(min(Q.values()) for Q in tables.values())), 10)


def contrast_bound():
    """Check the polynomial log-gap certificate over asymmetric rational arcs."""
    grid = (F(1, 256), F(1, 4), F(3, 4), F(63, 64), F(255, 256), F(1))
    for m, x, y in product(grid[:-1], repeat=3):
        if not m <= x <= y:
            continue
        for b, c, g in product(grid, grid, grid[:-1]):
            h = 1 - g
            p = (g*x*b+h*y*c)*(g*y*b+h*x*c)*m
            r = x*y*(g*m*b+h*c)*(g*b+h*m*c)
            assert 0 < p < r <= x*y*max(b, c)
            assert r-p >= r*g*h*min(b, c)*(1-y)**2


def parallel_edges():
    """A parallel pair between branching vertices with a mutation-free parental edge."""
    ordinary = [(4, 0), (4, 1), (4, 5), (6, 7), (7, 2), (7, 3)]
    fixed = [(u, v, kernel("K3P", i)) for i, (u, v) in enumerate(ordinary)]
    switches = [[(F(1, 5), (5, 6, (F(1), F(0), F(0), F(0)))),
                 (F(4, 5), (5, 6, kernel("K3P", 1)))]]
    _, profiles, (_, loops) = compute_tables(4, fixed, switches)
    assert not loops and profiles[(0, 1, 2, 3)] == dc.bridge(0, 1, 2, 3)


def alignment():
    rows = ["A"*16384]*2 + ["A"*10240 + "C"*2048 + "G"*2048 + "T"*2048]*2
    assert dc.infer(rows, 0.05)[1] == {(0, 1, 2, 3): dc.bridge(0, 1, 2, 3)}
    assert dc.infer(["AAAA"]*4, 0.05) is None
    assert dc.dyadic(4, [dc.bridge(0, 1, 2, 3), dc.cycle(0, 1, 2, 3)]) is None


if __name__ == "__main__":
    alignment()
    contrast_bound()
    parallel_edges()
    signal = triangle()
    two_triangles()
    results = {"JC_star_crossing_magnitude": signal,
               "minimum_moment_linked_cycles": {m: linked_cycles(m) for m in ("K2P", "K3P")}}
    print(json.dumps(dict(results, status="PASS"), indent=2))
