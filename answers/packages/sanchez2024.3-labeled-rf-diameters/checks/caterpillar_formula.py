#!/usr/bin/env python3
"""Literal edit-graph BFS, independent of the quartet-run lower bound.

Trees are rooted at the distinguished leaf 0 solely for canonical encoding.
An internal node is (color, sorted tuple of children), a leaf is (taxon,).
Every internal node has at least two children. No degree-two intermediate
vertices, tree-size cutoff, monotone-path restriction, or assumed star path
is used in the exhaustive graph.
"""
from collections import deque
from functools import lru_cache
from itertools import combinations, product
import argparse
import json
from pathlib import Path


def node(color, children):
    return color, tuple(sorted(children))


def leaf(t):
    return len(t) == 1


@lru_cache(None)
def neighbors(t, metric="ELRF"):
    if leaf(t):
        return ()
    c, children = t
    out = {node(1 - c, children)}
    for i, child in enumerate(children):
        if not leaf(child):
            # Delete the child node. LRF may retain either endpoint label.
            if metric == "LRF" or child[0] == c:
                merged = children[:i] + child[1] + children[i + 1:]
                out.add(node(c, merged))
                if metric == "LRF":
                    out.add(node(child[0], merged))
        for changed in neighbors(child, metric):
            out.add(node(c, children[:i] + (changed,) + children[i + 1:]))
    # Insert one internal node. The parent still needs two children.
    for k in range(2, len(children)):
        for positions in combinations(range(len(children)), k):
            chosen = set(positions)
            inside = tuple(children[i] for i in positions)
            outside = tuple(x for i, x in enumerate(children) if i not in chosen)
            for new_color in ((c,) if metric == "ELRF" else (0, 1)):
                out.add(node(c, outside + (node(new_color, inside),)))
                if metric == "LRF":
                    # The inserted vertex may be on the anchor side of the
                    # surviving old vertex. It then becomes the subtree root.
                    out.add(node(new_color, outside + (node(c, inside),)))
    out.discard(t)
    return tuple(sorted(out))


def entire_graph(n, metric):
    initial = node(0, ((i,) for i in range(1, n)))
    ids = {initial: 0}
    states = [initial]
    graph = []
    for t in states:
        row = []
        for u in neighbors(t, metric):
            if u not in ids:
                ids[u] = len(states)
                states.append(u)
            row.append(ids[u])
        graph.append(tuple(row))
    for i, row in enumerate(graph):
        assert all(i in graph[j] for j in row), "Edit graph is not symmetric"
    return states, ids, graph


def distances(graph, start):
    d = [-1] * len(graph)
    d[start] = 0
    q = deque([start])
    while q:
        v = q.popleft()
        for u in graph[v]:
            if d[u] < 0:
                d[u] = d[v] + 1
                q.append(u)
    assert min(d) >= 0
    return d


def caterpillar(order, colors):
    """Unrooted caterpillar, with order[0]=0, endpoint cherries at both ends."""
    assert order[0] == 0 and len(colors) == len(order) - 2
    t = node(colors[-1], ((order[-2],), (order[-1],)))
    for i in range(len(colors) - 2, -1, -1):
        t = node(colors[i], ((order[i + 1],), t))
    return t


def runs(word, color):
    return sum(x == color and (i == 0 or word[i - 1] != color)
               for i, x in enumerate(word))


def formula(w, v):
    return len(w) + len(v) - 2 + min(
        runs(w, 0) + runs(v, 0), runs(w, 1) + runs(v, 1))


def run(max_n=6):
    rows = []
    total_formula_pairs = 0
    for n in range(3, max_n + 1):
        states, ids, graph = entire_graph(n, "ELRF")
        diameter = 0
        # Full graph diameters through n=5. For n=6, check all 16 x 16
        # colorings of the two opposing caterpillars and all distances from
        # each source; graph construction itself is exhaustive.
        sources = range(len(states)) if n <= 5 else []
        saved = {}
        for i in sources:
            d = distances(graph, i)
            diameter = max(diameter, max(d))
            saved[i] = d
        pairs = 0
        if n >= 4:
            order_a = list(range(n))
            order_b = [0, n - 2] + list(range(2, n - 2)) + [1, n - 1]
            for w in product((0, 1), repeat=n - 2):
                a = ids[caterpillar(order_a, w)]
                d = saved.get(a)
                if d is None:
                    d = distances(graph, a)
                for v in product((0, 1), repeat=n - 2):
                    b = ids[caterpillar(order_b, v)]
                    assert d[b] == formula(w, v), (n, w, v, d[b], formula(w, v))
                    diameter = max(diameter, d[b])
                    pairs += 1
        assert diameter == 3 * n - 8
        total_formula_pairs += pairs
        lrf_states, lrf_ids, lrf_graph = entire_graph(n, "LRF")
        assert set(states) == set(lrf_states)
        if n == 3:
            a = lrf_ids[node(0, ((1,), (2,)))]
            b = lrf_ids[node(1, ((1,), (2,)))]
        else:
            a = lrf_ids[caterpillar(order_a, (0,) * (n - 2))]
            b = lrf_ids[caterpillar(order_b, (1,) * (n - 2))]
        assert distances(lrf_graph, a)[b] == 2 * n - 5
        rows.append({"leaves": n, "states": len(states),
                     "ELRF_undirected_edges": sum(map(len, graph)) // 2,
                     "ELRF_diameter": diameter,
                     "diameter_search": "all sources" if n <= 5 else "specified sources; upper bound is theoretical",
                     "opposing_caterpillar_color_pairs": pairs,
                     "LRF_extremizer_distance": 2 * n - 5})
    receipt = {"status": "passed", "method": "complete literal edit graphs; breadth-first shortest paths",
               "Lean": "source-reviewed draft; not compiled",
               "formula_pairs": total_formula_pairs, "instances": rows}
    destination = Path(__file__).with_name("formula_verification.json")
    destination.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=6)
    run(parser.parse_args().max_n)
