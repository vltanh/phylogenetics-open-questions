"""Exact graph and profile checks for the two published figures and binary stack swaps."""

from collections import Counter
from functools import cache
from itertools import combinations
from random import Random

from augment import augment


def parents(graph, child):
    return [p for p, children in graph.items() if child in children]


def valid(graph, leaves, binary=False):
    root = [v for v in graph if not parents(graph, v)]
    assert len(root) == 1
    assert all(len(cs) == len(set(cs)) and all(c in graph for c in cs) for cs in graph.values())
    assert {v for v, cs in graph.items() if not cs} == set(leaves)
    for v, cs in graph.items():
        d, k = len(parents(graph, v)), len(cs)
        if v == root[0]:
            assert k == 2 or (k == 0 and len(graph) == 1)
        elif v in leaves:
            assert d == 1
        else:
            assert (d == 1 and k == 2) or (d >= 2 and k == 1)
        assert not binary or d <= 2

    def descend(v, active):
        assert v not in active
        for c in graph[v]:
            descend(c, {*active, v})

    for v in graph:
        descend(v, set())


def vectors(graph, leaves):
    @cache
    def path_from(v, x):
        return int(v == x) + sum(path_from(c, x) for c in graph[v])

    return {v: tuple(path_from(v, x) for x in leaves) for v in graph}


def ordinary(graph, leaves):
    by_vertex = vectors(graph, leaves)
    return sorted(by_vertex[v] for v in graph if v not in leaves)


def reducible(graph, leaves):
    for a, b in combinations(leaves, 2):
        pa, pb = parents(graph, a)[0], parents(graph, b)[0]
        if pa == pb:
            yield ("cherry", a, b)
        else:
            if len(parents(graph, pb)) >= 2 and pb in graph[pa]:
                yield ("cut", a, b)
            if len(parents(graph, pa)) >= 2 and pa in graph[pb]:
                yield ("cut", b, a)


def suppress(graph, v):
    ps, cs = parents(graph, v), graph[v]
    assert len(ps) == len(cs) == 1
    p, c = ps[0], cs[0]
    assert c not in graph[p]
    graph[p] = tuple(c if u == v else u for u in graph[p])
    del graph[v]


def reduce_one(graph, leaves, move):
    assert move in list(reducible(graph, leaves))
    kind, a, b = move
    result = dict(graph)
    pa, pb = parents(graph, a)[0], parents(graph, b)[0]
    if kind == "cherry":
        del result[b]
        result[pa] = (a,)
        if parents(result, pa):
            suppress(result, pa)
        else:
            del result[pa]
        return result, tuple(x for x in leaves if x != b)
    result[pa] = tuple(c for c in result[pa] if c != pb)
    suppress(result, pa)
    if len(parents(result, pb)) == 1:
        suppress(result, pb)
    return result, leaves


def reduced(graph, leaves):
    while len(graph) > 1:
        move = next(reducible(graph, leaves), None)
        if move is None:
            break
        graph, leaves = reduce_one(graph, leaves, move)
        valid(graph, leaves)
    return graph


def stack_edges(graph):
    retics = {v for v in graph if len(parents(graph, v)) >= 2}
    return [(u, v) for u in retics for v in graph[u] if v in retics]


def published_figures():
    # Transcribed from Reichling–van Iersel–Murakami (2026), Fig. 1, p. 2.
    left = {"R": ("P", "Q"), "Q": ("P", "S"), "P": ("T",), "T": ("A", "B"),
            "S": ("A", "U"), "U": ("B", "c"), "A": ("a",), "B": ("b",),
            "a": (), "b": (), "c": ()}
    right = dict(left, R=("Q", "P"), Q=("T", "S"), P=("A", "B"))
    leaves = ("a", "b", "c")
    valid(left, leaves, binary=True)
    valid(right, leaves)
    expected = sorted([(3, 3, 1), (2, 2, 1), (1, 1, 1), (1, 1, 0),
                       (1, 1, 0), (0, 1, 1), (1, 0, 0), (0, 1, 0)])
    assert ordinary(left, leaves) == ordinary(right, leaves) == expected
    assert len(reduced(left, leaves)) == 1 and len(reduced(right, leaves)) > 1
    assert not stack_edges(left) and not stack_edges(right)
    assert sorted(len(parents(left, v)) for v in left) != sorted(len(parents(right, v)) for v in right)

    # Fig. 7, p. 13 of the same paper.
    left = {"rho": ("V", "R"), "V": ("A", "R"), "A": ("a", "S"),
            "R": ("S",), "S": ("b",), "a": (), "b": ()}
    right = dict(left, rho=("V", "S"), A=("a", "R"))
    leaves = ("a", "b")
    valid(left, leaves, binary=True)
    valid(right, leaves, binary=True)
    assert ordinary(left, leaves) == ordinary(right, leaves) == [(0, 1), (0, 1), (1, 1), (1, 2), (1, 3)]
    assert len(reduced(left, leaves)) == 1 and not list(reducible(right, leaves))
    assert stack_edges(left) == stack_edges(right) == [("R", "S")]
    assert collapse(left) == collapse(right)
    print("Verified the unrestricted published counterexample and the published binary nonorchard rival.")


def collapse(graph):
    graph = dict(graph)
    while edge := next(iter(stack_edges(graph)), None):
        u, v = edge
        del graph[u]
        for w in graph:
            graph[w] = tuple(v if c == u else c for c in graph[w])
            assert len(graph[w]) == len(set(graph[w]))
    return graph


def generate_orchard(n, retics, rng):
    # Start from a caterpillar and reverse valid reticulated-cherry cuts.
    leaves = tuple(range(n))
    graph = {i: () for i in leaves}
    graph[n] = (0, 1)
    for i in range(2, n):
        graph[n + i - 1] = (n + i - 2, i)
    for _ in range(retics):
        a, b = rng.sample(leaves, 2)
        pa, pb = parents(graph, a)[0], parents(graph, b)[0]
        u, v = max(graph) + 1, max(graph) + 2
        graph[pa] = tuple(u if c == a else c for c in graph[pa])
        graph[pb] = tuple(v if c == b else c for c in graph[pb])
        graph[u], graph[v] = (a, v), (b,)
    return graph, leaves


def switch_rival(graph, leaves, rng):
    all_profiles = vectors(graph, leaves)
    candidates = [(p, r) for r in graph if len(parents(graph, r)) == 2
                  for p in parents(graph, r) if len(parents(graph, p)) < 2]
    switches = [(p, r, q, s) for (p, r), (q, s) in combinations(candidates, 2)
                if p != q and r != s and all_profiles[r] == all_profiles[s]]
    if not switches:
        return None
    p, r, q, s = rng.choice(switches)
    result = dict(graph)
    result[p] = tuple(s if a == r else a for a in graph[p])
    result[q] = tuple(r if a == s else a for a in graph[q])
    return result


def small_swaps():
    rng = Random(571)
    source, rivals, nonorchard = 0, 0, 0
    for n in range(2, 7):
        for r in range(1, 7):
            for _ in range(20):
                graph, leaves = generate_orchard(n, r, rng)
                valid(graph, leaves, binary=True)
                assert len(reduced(graph, leaves)) == 1
                source += 1
                rival = switch_rival(graph, leaves, rng)
                if rival is None:
                    continue
                valid(rival, leaves, binary=True)
                profile = ordinary(graph, leaves)
                assert profile == ordinary(rival, leaves)
                augmented = augment(profile, n)
                for candidate in (graph, rival):
                    id_graph = collapse(candidate)
                    valid(id_graph, leaves)
                    mu = vectors(id_graph, leaves)
                    assert augmented == sorted((mu[v], len(parents(id_graph, v))) for v in id_graph)
                assert collapse(graph) == collapse(rival)
                rivals += 1
                nonorchard += len(reduced(rival, leaves)) != 1
    print(f"Tested {source} orchard sources and {rivals} profile-preserving binary swaps; "
          f"{nonorchard} rivals were nonorchard.")


if __name__ == "__main__":
    published_figures()
    small_swaps()
