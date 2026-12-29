"""Independent brute-force comparisons for mixed multigraphs and rooted projections."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from edge_support import Network
from mixed import align, bootstrap, contexts, distance, match_edges
from rooted import Rooted, recover, rooted_distance


def level_two(order="ABCDEF"):
    arcs = ((0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6),
            (3, 7), (5, 7), (4, 8), (6, 8), (3, 9), (4, 10),
            (5, 11), (6, 12), (7, 13), (8, 14))
    return Rooted(arcs, dict(enumerate(order, 9)))


def parallel(k):
    return Rooted(((0, 1), (0, 2), (1, 4), (2, 5), (2, 3), (3, 6)) + ((1, 3),) * k,
                  {4: "A", 5: "B", 6: "C"})


def terminal(n, swap):
    labels = list(range(1, n + 1))
    if swap:
        labels[-3], labels[-2] = labels[-2], labels[-3]
    arcs = [(v, v+1) for v in range(n-2)]
    arcs.extend((min(i, n-2), v+n) for i, v in enumerate(labels))
    return Rooted(tuple(arcs), {v+n: str(v) for v in labels})


def renamed(graph):
    vertices = sorted({x for uv in graph.edges for x in uv})
    names = {v: 200 - 7*i for i, v in enumerate(vertices)}
    return Network(tuple((names[v], names[u]) for u, v in reversed(graph.edges)),
                   {names[k]: v for k, v in graph.taxa.items()},
                   tuple((names[u], names[v]) for u, v in reversed(graph.hybrid_arcs)))


def occurrences(graph, mapping, signed):
    lines = Counter(frozenset((mapping[u], mapping[v])) for u, v in graph.edges)
    directed = Counter()
    if signed:
        for u, v in graph.hybrid_arcs:
            a, b = mapping[u], mapping[v]
            lines[frozenset((a, b))] -= 1
            directed[a, b] += 1
    return directed + lines


def brute(first, second, signed):
    x = {a for e in first.edges for a in e}
    y = {a for e in second.edges for a in e}
    if len(x) > len(y):
        return brute(second, first, signed)
    target = occurrences(second, {b: b for b in y}, signed)
    tips = {name: key for key, name in second.taxa.items()}
    start = {a: tips[first.taxa[a]] for a in first.taxa}
    internal = sorted(x-first.taxa.keys())
    best = 0
    for choice in permutations(y-second.taxa.keys(), len(internal)):
        mapping = {**start, **dict(zip(internal, choice, strict=True))}
        shared = occurrences(first, mapping, signed) & target
        best = max(best, sum(shared.values()))
    return max(len(first.edges), len(second.edges)) - best


def random_graph(random, n):
    inside = range(3, n+3)
    edges = [(i, random.choice(inside)) for i in range(3)]
    edges.extend((i, i+1) for i in range(3, n+2))
    edges.extend((random.choice(inside), random.choice(inside)) for _ in range(random.randrange(6)))
    arrows = tuple((u, v) if random.randrange(2) else (v, u)
                   for u, v in edges if random.randrange(2))
    return Network(tuple(edges), {0: "x", 1: "y", 2: "z"}, arrows)


def multigraphs():
    random = Random(1188)
    graphs = [random_graph(random, n) for n in (1, 2, 3, 4) for _ in range(3)]
    graphs += [renamed(g) for g in graphs[::4]]
    for g in graphs:
        for signed, simple in product((False, True), repeat=2):
            for radius in (0, 1, 3, None):
                opts = dict(radius=radius, simple=simple, semidirected=signed)
                assert Counter(contexts(g, **opts)) == Counter(contexts(renamed(g), **opts))
    for signed in (True, False):
        ds = {}
        full = [set(contexts(g, radius=None, semidirected=signed)) for g in graphs]
        for i, j in product(range(len(graphs)), repeat=2):
            a, b = graphs[i], graphs[j]
            result = align(a, b, signed)
            d = result.distance
            assert d == brute(a, b, signed)
            assert len(result.edge_pairs) == max(len(a.edges), len(b.edges)) - d
            assert len(set(x for x, _ in result.edge_pairs)) == len(result.edge_pairs)
            assert len(set(y for _, y in result.edge_pairs)) == len(result.edge_pairs)
            assert (d == 0) == bool(full[i] & full[j])
            if not signed:
                assert d <= directed[i, j]
            ds[i, j] = d
        if signed:
            directed = ds
        for i, j, k in product(range(len(graphs)), repeat=3):
            assert ds[i, j] == ds[j, i]
            assert ds[i, k] <= ds[i, j]+ds[j, k]


def examples():
    cycle = Rooted(((0, 1), (0, 2), (1, 2), (1, 3), (2, 4), (4, 5), (4, 6)),
                   {3: "A", 5: "B", 6: "C"})
    loop = Rooted(((0, 1), (0, 1), (1, 2), (2, 3), (2, 4)), {3: "A", 4: "B"})
    assert Counter(cycle.project().hybrid_arcs)[1, 2] == 2
    assert loop.project().hybrid_arcs == ((1, 1),)
    left, right = level_two(), level_two("ACBDEF")
    for rooted in (cycle, loop, left, right, parallel(1), parallel(2)):
        recovered = recover(rooted.mark("*"), "*")
        assert Counter(recovered.arcs) == Counter(rooted.arcs)
        assert recovered.taxa == rooted.taxa
        assert align(rooted.project(), recovered.project()).distance == 0
    a, b = left.project(), right.project()
    for signed in (True, False):
        assert distance(a, b, signed) == 2
        assert rooted_distance(left, right, signed) == 1
        matches = []
        for radius in (0, 1, 2, 3, None):
            opts = dict(semidirected=signed, radius=radius)
            count = len(match_edges(a, b, **opts))
            matches.append(count)
            support = bootstrap(a, [(renamed(b), 3), (a, 2)], **opts)
            assert sum(support) == Fraction(3*count+2*len(a.edges), 5)
        assert matches == sorted(matches, reverse=True)
        assert matches == [15, 13, 2, 0, 0]

    first = Rooted(((4, 0), (4, 5), (5, 1), (5, 6), (6, 2), (6, 3)), dict(enumerate("ABCD")))
    other = Rooted(((4, 3), (4, 6), (6, 2), (6, 5), (5, 0), (5, 1)), dict(enumerate("ABCD")))
    assert distance(first.project(), other.project()) == 0
    assert rooted_distance(first, other) == 1
    assert rooted_distance(first, first) == 0
    for n in range(4, 10):
        u, v = terminal(n, False), terminal(n, True)
        assert distance(u.project(), v.project()) == 2
        assert rooted_distance(u, v) == 1

    many, one = parallel(2).project(), parallel(1).project()
    assert distance(many, one) == 1
    opts = dict(radius=None, simple=True)
    sample = [(one, 3), (many, 1)]
    support = bootstrap(many, sample, **opts)
    assert [s for s in support if s != 1] == [Fraction(5, 8)] * 2
    assert sum(support) == Fraction(25, 4)
    assert len(match_edges(many, one, **opts)) == len(one.edges)
    assert not match_edges(many, one, radius=None)
    assert bootstrap(many, [(renamed(one), 3), (renamed(many), 1)], **opts) == support


def invalid():
    tree = terminal(4, False)
    graph = tree.project()
    wrong = Network(graph.edges, {**graph.taxa, 5: "other"})
    for test in (lambda: contexts(graph, -1),
                 lambda: bootstrap(graph, []),
                 lambda: bootstrap(graph, [(graph, -2)]),
                 lambda: align(graph, wrong),
                 lambda: distance(graph, graph, budget=0),
                 lambda: contexts(Network(graph.edges, graph.taxa, ((13, 15),))),
                 lambda: Rooted(tree.arcs + ((1, 0),), tree.taxa).project(),
                 lambda: tree.mark("1"),
                 lambda: recover(graph, "missing")):
        try:
            test()
        except ValueError:
            continue
        raise AssertionError("invalid graph or parameter was accepted")


def check():
    multigraphs()
    examples()
    invalid()


if __name__ == "__main__":
    check()
    print("Mixed-graph distances, orientation and context tests passed.")
