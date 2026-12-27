"""Compare the forced orientation with enumeration and check selector gadgets."""

from collections import defaultdict
from itertools import combinations, product
from pathlib import Path
from random import Random
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from orientation import (adjacency, allocations, bridges, class_orientation,
                         clique_selector_accepts, cyclic_components, force_orientation,
                         selector_network, selector_pattern, undirected)


def enumerated(edges, root_edge):
    root = max(max(e) for e in edges) + 1
    a, b = root_edge
    rest = sorted(edges - {root_edge})
    for directions in product((0, 1), repeat=len(rest)):
        arcs = {(root, a), (root, b)}
        for (u, v), sign in zip(rest, directions, strict=True):
            arcs.add((u, v) if sign == 0 else (v, u))
        parents, children = defaultdict(set), defaultdict(set)
        for u, v in arcs:
            parents[v].add(u)
            children[u].add(v)
        vertices = {v for e in arcs for v in e}
        if any(len(parents[v]) not in {1, 2} or not children[v] and len(parents[v]) != 1
               for v in vertices - {root}):
            continue
        active = {root}
        hidden = vertices - active
        while additions := {v for v in hidden if parents[v] <= active}:
            active.update(additions)
            hidden.difference_update(additions)
        if not hidden:
            yield frozenset(v for v in vertices if len(parents[v]) == 2), (root, arcs)


def brute_test():
    samples = (
        {(0, 1), (0, 2), (0, 3)},
        {(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)},
        {(0, 1), (1, 2), (2, 3), (0, 3), (1, 4), (0, 5), (2, 6), (3, 7)},
        {(0, 1), (1, 2), (2, 3), (0, 3), (0, 2), (1, 4), (3, 5)},
        {(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (2, 3),
         (0, 6), (1, 7), (4, 8), (5, 9)},
    )
    checks = 0
    for edges in samples:
        vertices = adjacency(edges)
        r = len(edges) - len(vertices) + 1
        candidates = {v for e in edges - bridges(vertices) for v in e}
        components = list(cyclic_components(vertices, bridges(vertices)))
        allocated = {frozenset(row) for row in allocations(components)}
        assert len(allocated) == len(list(allocations(components)))
        for root in edges:
            exact = {}
            for retics, state in enumerated(edges, root):
                assert retics not in exact
                assert retics <= candidates
                assert retics in allocated
                exact[retics] = state
            for targets in combinations(sorted(candidates), r):
                assert force_orientation(edges, root, set(targets)) == exact.get(frozenset(targets))
                checks += 1
        assert class_orientation(edges, lambda root, arcs: len(arcs) == len(edges) + 1)
    return checks


def patterns_test():
    relabeling_trials = 0
    exact_decodes = 0
    candidates_checked = 0
    rng = Random(70012)
    for m in (3, 4):
        slots = tuple(combinations(range(m), 2))
        for inclusion in product((0, 1), repeat=len(slots)):
            input_graph = {a for a, bit in zip(slots, inclusion, strict=True) if bit}
            for k in range(2, m + 1):
                edges, root, options = selector_network(m, k, input_graph)
                assert selector_pattern(adjacency(edges), edges) == (root, input_graph, options)
                exact_decodes += 1
                if m == 3:
                    proposals = product(range(m), repeat=k)
                else:
                    proposals = combinations(range(m), k)
                for proposed in proposals:
                    retics = {row[v] for row, v in zip(options, proposed, strict=True)}
                    orientation = force_orientation(edges, root, retics)
                    assert orientation is not None
                    expected = all(undirected(a, b) in input_graph
                                   for a, b in combinations(proposed, 2))
                    assert clique_selector_accepts(*orientation) == expected
                    candidates_checked += 1
                if exact_decodes % 7 == 0:
                    ordered = sorted(adjacency(edges))
                    renaming = dict(zip(ordered, rng.sample(ordered, len(ordered)), strict=True))
                    shuffled = {undirected(renaming[u], renaming[v]) for u, v in edges}
                    expected_options = [[renaming[v] for v in row] for row in options]
                    assert selector_pattern(adjacency(shuffled), shuffled) == (
                        undirected(*(renaming[v] for v in root)), input_graph, expected_options)
                    relabeling_trials += 1
    return exact_decodes, candidates_checked, relabeling_trials


if __name__ == "__main__":
    exact = brute_test()
    decoded, selections, relabelings = patterns_test()
    print(json.dumps({"brute_orientations_compared": exact, "stored_graphs_decoded": decoded,
                      "selector_assignments_checked": selections, "relabelings": relabelings}, indent=2))
