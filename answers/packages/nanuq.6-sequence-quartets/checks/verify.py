"""Check local rules, explicit switchings, sequence tables and asymmetric errors."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod

from infer import (candidates, distance, frequencies, infer, marker_calls, pair_calls,
                   radius, region, resolve, retained, rules, score)


def trees(q):
    """Yield child-to-parent maps with a virtual incoming edge at the root."""
    root = frozenset(q)
    if len(q) == 1:
        yield {root: None}
        return
    for size in range(len(q)-1):
        for side in combinations(q[1:], size):
            x = frozenset((q[0], *side))
            y = root - x
            for left, right in product(trees(sorted(x)), trees(sorted(y))):
                yield left | right | {root: None, x: root, y: root}


def one_hybrid(q):
    """Insert a gall above a nonempty proper subset of the taxa."""
    for base in trees(q):
        for x in base:
            yield base | {"s": base[x], "h": ("s", "s"), x: "h"}
    for size in range(1, len(q)):
        for cut in combinations(q, size):
            rest = sorted(set(q)-set(cut))
            for base, child in product(trees(rest), trees(cut)):
                for x, y in combinations_with_replacement(base, 2):
                    graph = base | child | {frozenset(cut): "h"}
                    if x == y:
                        graph.update({"s": graph[x], "t": "s", x: "t"})
                    else:
                        graph.update({"s": graph[x], "t": graph[y], x: "s", y: "t"})
                    graph["h"] = ("s", "t")
                    yield graph


def disjoint_cycles():
    graph = {"root": None}
    for base in (0, 3):
        t, l, r, h = (s + str(base) for s in "tlrh")
        graph.update({t: "root", l: t, r: t, h: (l, r), frozenset({base}): l,
                      frozenset({base+1}): r, frozenset({base+2}): h})
    return graph


def clusters(q, graph):
    assert sum(p is None for p in graph.values()) == 1
    hybrids = {h: p for h, p in graph.items() if isinstance(p, tuple)}
    assert all(set(parents) <= set(graph) for parents in hybrids.values())
    outdegree = Counter(p for x in graph.values() for p in
                        (x if isinstance(x, tuple) else (x,)) if p is not None)
    for x in graph:
        assert outdegree[x] == (1 if x in hybrids else 0 if isinstance(x, frozenset)
                                and len(x) == 1 else 2)
    for state in product(*hybrids.values()):
        parents = graph | dict(zip(hybrids, state))
        below = {v: set() for v in graph}
        for i in q:
            node = frozenset({i})
            while node is not None:
                assert i not in below[node]
                below[node].add(i)
                node = parents[node]
        yield from map(frozenset, below.values())


def graph_check(q, graph):
    cl = tuple(clusters(q, graph))
    support = {(frozenset(pair), c) for s in set(cl) for pair in combinations(s, 2)
               for c in set(q)-s}
    output = {}
    for taxa in combinations(q, 4):
        displays = {p for p in candidates(taxa)
                    if any(s & set(taxa) in (p, set(taxa)-p) for s in cl)}
        assert len(displays) in (1, 2)
        assert retained(taxa, support) == displays
        truth = ("tree", next(iter(displays))) if len(displays) == 1 else (
            "cycle", next(iter(candidates(taxa)-displays)))
        assert resolve(taxa, support) == truth
        assert region(taxa, support, support) == {truth}
        output[taxa] = truth
    d = distance(len(q), output)
    for x, y in combinations(q, 2):
        # The distance averages tree contributions over distinct displayed resolutions.
        total = F(2*len(q) - 4)
        for taxa in output:
            if {x, y} <= set(taxa):
                cuts = retained(taxa, support)
                total += F(2, len(cuts)) * sum((x in s) != (y in s) for s in cuts)
        assert d[x][y] == d[y][x] == total and d[x][x] == 0
    return support, cl


def graph_tests():
    q = tuple(range(4))
    for graph in trees(q):
        graph_check(q, graph)
    for graph in one_hybrid(q):
        graph_check(q, graph)
    graph_check(tuple(range(6)), disjoint_cycles())


def marker_test():
    q = tuple(range(4))
    graph = {"root": None, frozenset({0}): "root", "t": "root", "l": "t",
             "r": "t", "h": ("l", "r"), frozenset({1}): "l", frozenset({2}): "r",
             frozenset({3}): "h"}
    support, cl = graph_check(q, graph)
    u = [F(i, 20) for i in q]
    v = [F(1, 4+i) for i in q]
    states = [(s, F(2*(i+1), len(cl)*(len(cl)+1))) for i, s in enumerate(cl)]

    def channel(i, truth, y):
        success = 1-v[i] if truth else u[i]
        return success if y else 1-success

    cols = {y: sum(weight * prod(channel(i, i in s, y[i]) for i in q)
                   for s, weight in states) for y in product((0, 1), repeat=len(q))}
    assert sum(cols.values()) == 1 and min(cols.values()) >= 0
    signals = set()
    for a, b, c in permutations(q, 3):
        mean = sum(p * score(y, u, v, a, b, c) for y, p in cols.items())
        mass = sum(p for s, p in states if {a, b} <= s and c not in s)
        gap = prod(1-u[i]-v[i] for i in (a, b, c)) * mass
        assert 2*mean == 1+gap
        assert (gap > 0) == ((frozenset((a, b)), c) in support)
        if gap:
            signals.add(gap)
    r = min(signals)/5
    low, point, high = marker_calls(4, cols, r, u, v)
    assert low == point == support <= high
    truth = ("cycle", frozenset((0, 3)))
    assert resolve(q, point) == truth and truth in region(q, low, high)


def pair_test():
    alphabet = (0, 1, 2)
    q = tuple(range(4))
    truth = ("cycle", frozenset((0, 3)))
    # The first taxon is independent. With probability 1/4 the others agree.
    # Otherwise one hybrid parent shares a rank-one contrast with the hybrid.
    for tie in (False, True):
        left = (1, -1, 0)
        right = left if tie else (0, 1, -1)
        columns = {(a, b, c, d): F(int(b == c == d), 36) +
                   F(3, 4)*(F(1, 81) + F(left[b]*left[d]+right[c]*right[d], 324))
                   for a, b, c, d in product(alphabet, repeat=4)}
        assert sum(columns.values()) == 1 and min(columns.values()) >= 0
        f = frequencies(columns, alphabet)
        assert f[1, 3][0] == f[2, 3][0] > f[1, 2][0] > f[0, 1][0]
        assert (f[1, 3] == f[2, 3]) == tie
        low, point, high = pair_calls(4, f, F(1, 1000))
        assert truth in region(q, low, high)
        if not tie:
            assert resolve(q, point) == truth
        else:
            assert resolve(q, point) != truth


def boundary_test():
    r = F(1, 20)
    populations = [((3, 3, 3), [True, False, False]),
                   ((3, 3, 3), [False, True, True]),
                   ((3, 9, 9), [False, True, True]),
                   ((3, 9, 9), [True, False, False]),
                   ((9, 3, 3), [True, False, False]),
                   ((3, 8, 13), [False, True, True])]
    for means, labels in populations:
        for delta in product((-1, 0, 1), repeat=3):
            scores = [(r*(m+d),) for m, d in zip(means, delta)]
            for i, j, k in permutations(range(3)):
                low, point, high = rules(scores[i], scores[j], scores[k], r)
                assert low <= labels[i] <= high
                gaps = [abs(a-b) for a, b in combinations(means, 2) if a != b]
                if gaps and min(gaps) > 4 and (sum(labels) == 1 or len(set(means)) == 3):
                    assert point == labels[i]


def input_test():
    base = {"taxa": list("abcd"), "alpha": "1/20"}
    # Perfect duplication inside each unit has no effect on the radius.
    cases = [{"alphabet": "01", "blocks": [["1100"]*length]*1000} for length in (1, 4)]
    out = [infer(base | case) for case in cases]
    assert out[0] == out[1]
    assert out[0]["quartets"][0]["point"]["kind"] == "tree"
    assert out[0]["distance"][0] == [0, 4, 6, 6]
    data = base | {"markers": ["1100"]*1000, "u": [0]*4, "v": [0]*4}
    assert infer(data)["distance"] == out[0]["distance"]
    r = radius(F(1, 1000), 4, 5, F(1, 20))
    assert F(out[0]["radius"]) == r and F(8, 3)**int(2000*r*r) >= 3200
    for invalid in ({"alphabet": "01", "blocks": [["000?"]]},
                    {"u": [1]*4, "v": [0]*4, "markers": ["1010"]}):
        try:
            infer(base | invalid)
        except ValueError:
            continue
        raise AssertionError(invalid)


if __name__ == "__main__":
    graph_tests()
    marker_test()
    pair_test()
    boundary_test()
    input_test()
    print("Graph switchings, marker laws, pair frequencies, radius and distance checks passed.")
