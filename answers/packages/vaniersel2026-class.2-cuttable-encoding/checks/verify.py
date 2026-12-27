#!/usr/bin/env python3
"""Check the reconstruction and shortest-distance collisions on synthetic graphs."""

from collections import Counter, defaultdict
from heapq import heappop, heappush
from itertools import combinations, count
from pathlib import Path
import sys

import induced
import kernels
import quarnets
import unit

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from shortest_reconstruction import adjacency, edge, recover


def shortest(leaves, weights):
    graph = defaultdict(list)
    for (x, y), weight in weights.items():
        graph[x].append((y, weight))
        graph[y].append((x, weight))
    distances = {}
    for x in leaves:
        found = {x: 0}
        queue = [(0, x)]
        while queue:
            value, u = heappop(queue)
            if found[u] != value:
                continue
            for v, weight in graph[u]:
                candidate = value + weight
                if candidate < found.get(v, float("inf")):
                    found[v] = candidate
                    heappush(queue, (candidate, v))
        distances.update({edge(x, y): found[y] for y in leaves if y != x})
    return distances


def verify_isomorphism(labels, first, second):
    graphs = [adjacency(edges, set(v for e in edges for v in e)) for edges in (first, second)]
    colors = [{v: ("label", v) if v in labels else ("vertex",) for v in graph}
              for graph in graphs]
    while True:
        signatures = {}
        refined = [{v: signatures.setdefault((old[v], tuple(sorted(old[w] for w in ns))),
                                             len(signatures))
                    for v, ns in graph.items()}
                   for old, graph in zip(colors, graphs)]
        assert Counter(refined[0].values()) == Counter(refined[1].values())
        if len(set(refined[0].values())) == len(set(colors[0].values())):
            # Each graph in the test family has a discrete final refinement.
            assert len(set(refined[0].values())) == len(graphs[0])
            other = {c: v for v, c in refined[1].items()}
            match = {v: other[c] for v, c in refined[0].items()}
            assert all(match[x] == x for x in labels)
            assert {edge(match[x], match[y]) for x, y in first} == second
            return
        colors = refined


def add_leaf(vertex, new, labels, edges):
    leaf = next(new)
    labels.add(leaf)
    edges.add(edge(vertex, leaf))


def add_path(a, b, count_ports, new, labels, edges):
    path = [a] + [next(new) for _ in range(count_ports - 2)] + [b]
    edges.update(edge(x, y) for x, y in zip(path, path[1:]))
    for vertex in path:
        add_leaf(vertex, new, labels, edges)


def caterpillar(tips, new):
    terminals = [next(new) for _ in range(tips)]
    backbone = [next(new) for _ in range(tips - 2)]
    incident = [backbone[0]] + backbone + [backbone[-1]]
    edges = {edge(x, y) for x, y in zip(backbone, backbone[1:])}
    edges.update(edge(x, y) for x, y in zip(terminals, incident))
    return terminals, backbone, edges


def joined_caterpillar(n, q, short_port=False):
    new = count()
    terminals, backbone, edges = caterpillar(n, new)
    labels = set()
    if short_port:
        a, b = backbone[1:3]
        p = next(new)
        edges.remove(edge(a, b))
        edges |= {edge(a, p), edge(p, b)}
        add_leaf(p, new, labels, edges)
    for a, b in zip(terminals[:n // 2], terminals[n // 2:]):
        add_path(a, b, q, new, labels, edges)
    return labels, edges


def two_forest_components(q):
    new = count()
    left, _, edges = caterpillar(6, new)
    right, _, other = caterpillar(6, new)
    edges.update(other)
    labels = set()
    for a, b in zip(left, right):
        add_path(a, b, q, new, labels, edges)
    return labels, edges


def cycle(n):
    new = count(n)
    edges = {edge(i, (i + 1) % n) for i in range(n)}
    labels = set()
    for vertex in range(n):
        add_leaf(vertex, new, labels, edges)
    return labels, edges


def published_alt_path(swapped):
    pairs = ((10, 11), (12, 13))
    (a, b), (c, d) = reversed(pairs) if swapped else pairs
    edges = {edge(x, y) for x, y in ((0, 1), (0, 2), (2, 3), (3, 1), (0, 4),
                                     (1, 4), (4, 5), (5, 6), (6, 7), (7, 5),
                                     (2, a), (3, b), (6, c), (7, d))}
    return set(range(10, 14)), edges


def weighted_pairs(q):
    new = count(4)
    outer = set()
    labels = set()
    for a in range(4):
        b = (a + 1) % 4
        p, s = next(new), next(new)
        outer |= {edge(a, p), edge(s, b)}
        add_path(p, s, max(q, 2), new, labels, outer)
    weight = {e: 1 for e in outer}
    shortcut = max(q, 2) + 1
    first = weight | {edge(x, y): shortcut for x, y in ((0, 1), (2, 3))}
    second = weight | {edge(x, y): shortcut for x, y in ((0, 3), (1, 2))}
    # Peeling from fixed leaves determines each port and then every hub.
    vertices = set(v for e in first for v in e)
    assert len(labels) == 4 * max(q, 2)
    graphs = [adjacency(w, vertices) for w in (first, second)]
    for graph in graphs:
        assert all(len(ns) == (1 if u in labels else 3) for u, ns in graph.items())
    pinned = set(labels)
    seen = set()
    while seen != pinned:
        seen = pinned.copy()
        for x in seen:
            left, right = [set(g[x]) - seen for g in graphs]
            if len(left) == 1:
                assert left == right
                pinned.update(left)
    assert pinned == vertices
    assert set(first) != set(second)
    return labels, first, second


def displayed_quartets(leaves, edges):
    graph = adjacency(edges, set(v for e in edges for v in e))

    def paths(a, b, visited):
        if a == b:
            yield visited
            return
        for u in graph[a]:
            if not (visited & (1 << u)) and (u == b or u not in leaves):
                yield from paths(u, b, visited | (1 << u))

    joins = {edge(a, b): list(paths(a, b, 1 << a)) for a, b in combinations(leaves, 2)}
    for a, b, c, d in combinations(sorted(leaves), 4):
        splits = (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c)))
        yield tuple(any(not (u & v) for u in joins[first] for v in joins[second])
                    for first, second in splits)


def run():
    examples = [
        (cycle(6), 5),
        (joined_caterpillar(6, 6), 5),
        (joined_caterpillar(20, 5), 4),
        (joined_caterpillar(40, 5), 4),
        (joined_caterpillar(6, 7, short_port=True), 6),
        (two_forest_components(6), 5),
    ]
    for (labels, edges), threshold in examples:
        matrix = shortest(labels, dict.fromkeys(edges, 1))
        reconstructed = recover(labels, matrix, threshold)
        verify_isomorphism(labels, edges, reconstructed)
    labels, first = published_alt_path(False)
    _, second = published_alt_path(True)
    assert shortest(labels, dict.fromkeys(first, 1)) == shortest(labels, dict.fromkeys(second, 1))
    for q in (1, 2, 6, 12):
        labels, first, second = weighted_pairs(q)
        assert shortest(labels, first) == shortest(labels, second)
    for q in (1, 2, 5, 6):
        labels, first, second = weighted_pairs(q)
        expected = [(True, False, True)] * sum(1 for _ in combinations(labels, 4))
        assert list(displayed_quartets(labels, first)) == expected
        assert list(displayed_quartets(labels, second)) == expected
    print("PASS: exact all-quartets collisions for q = 1, 2, 5, 6")
    print(f"PASS: exact label-preserving recovery of {len(examples)} networks up to level 20")
    print("PASS: published unit-distance collision and positive-weight collisions for q = 1, 2, 6, 12")


if __name__ == "__main__":
    run()
    unit.run()
    quarnets.run()
    kernels.run()
    induced.run()
