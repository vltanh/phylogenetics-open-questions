"""Check exact moments by enumeration of literal graph restrictions and permutations."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial
from pathlib import Path
import json

import local_moments as lm
import uniform as law
from rf_moments import graph_clusters, raw_rf


def restriction(net, xs):
    """Enumerate all paths into selected leaves and trim at the last common vertex."""
    arcs = net["edges"]
    leaves = tuple(next(v for v, t in net["leaves"].items() if t == x) for x in xs)

    def paths(t):
        parents = [x for x, y in arcs if y == t]
        if not parents:
            yield [t]
        for p in parents:
            for path in paths(p):
                yield path + [t]

    routes = [p for v in leaves for p in paths(v)]
    root = next(v for v in reversed(routes[0]) if all(v in p for p in routes))
    edges = {(a, b) for path in routes for a, b in
             zip(path[path.index(root):], path[path.index(root)+1:])}
    while True:
        ins = Counter(y for _, y in edges)
        outs = Counter(x for x, _ in edges)
        suppress = sorted(x for x in outs if ins[x] == outs[x] == 1)
        if not suppress:
            return lm.code(edges, leaves)
        x = suppress[-1]
        a = next(u for u, v in edges if v == x)
        b = next(v for u, v in edges if u == x)
        edges = {e for e in edges if x not in e} | {(a, b)}


def direct(taxa, net, r):
    full = {}
    for k in lm.ranks(r):
        d = {u: restriction(net, u) for u in permutations(taxa, k)}
        assert d == lm.restrictions(taxa, net, k)
        full.update({u: (k, v) for u, v in d.items()})
    reps = {u: v for u, v in full.items() if tuple(sorted(u)) == u}
    p = lm.profile(taxa, net, r)
    for tab, hist in ((reps, p[1]), (full, p[3])):
        assert hist == Counter((a, b, frozenset((i, j) for i, x in enumerate(u)
                             for j, y in enumerate(v) if x == y))
                             for u, a in tab.items() for v, b in tab.items())
    return p, reps, full


def stats(values):
    m = F(sum(values), len(values))
    return m, F(sum(x*x for x in values), len(values)) - m*m


def brute(taxa, a, b, r):
    x, reps, _ = direct(taxa, a, r)
    y, _, full = direct(taxa, b, r)
    ds = []
    for p in permutations(taxa):
        move = dict(zip(taxa, p))
        ds.append(2 * sum(tag != full[tuple(map(move.get, u))] for u, tag in reps.items()))
    expected = stats(ds)
    assert lm.moments(len(taxa), r, x, y) == lm.moments(len(taxa), r, y, x) == expected


def uniform_check():
    taxa = ["0", "1", "2"]
    data = {}
    for t in law.shapes(3):
        net = law.graph(t)
        reps = set()
        for p in permutations(taxa):
            g = dict(edges=net["edges"], leaves=dict(zip(net["leaves"], p)))
            trinet = restriction(g, taxa)
            reps.add(trinet)
            row = (graph_clusters(taxa, g),
                   { (x, restriction(g, x)) for x in combinations(taxa, 2)})
            if trinet in data:
                assert data[trinet] == row
            data[trinet] = row
        assert len(reps) * law.automorphisms(t) == factorial(3)
    nt, calc = law.uniform(3)
    assert nt == len(data) == 36
    rf, binet, tri, both = [], [], [], []
    for a, b in product(data, repeat=2):
        rf.append(raw_rf(data[a][0], data[b][0]))
        binet.append(len(data[a][1] ^ data[b][1]))
        tri.append(2*int(a != b))
        both.append(binet[-1] + tri[-1])
    assert calc == dict(rf=stats(rf), binet=stats(binet), trinet=stats(tri), both=stats(both))
    assert calc["trinet"] == (F(35, 18), F(35, 324))
    assert calc["rf"] == (F(53, 12), F(511, 144))
    assert calc["both"] == (F(107, 18), F(1259, 324))
    assert law.uniform(2)[1]["trinet"] == (0, 0)
    return calc


def main():
    example = json.loads(Path(__file__).with_name("triangle.json").read_text())
    for r in (2, 3, "both"):
        brute(example["taxa"], *example["networks"], r)
    for n in range(2, 7):
        taxa = list(map(str, range(n)))
        g = law.shapes(n)
        for i, j in [(0, -1), (len(g)//3, len(g)//2)]:
            a, b = map(law.graph, (g[i], g[j]))
            brute(taxa, a, b, "both")
    print(json.dumps(uniform_check(), default=str))


if __name__ == "__main__":
    main()
