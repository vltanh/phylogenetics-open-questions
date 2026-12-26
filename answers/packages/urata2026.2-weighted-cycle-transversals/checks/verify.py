"""Independent exhaustive checks for profiles, orientations, and basis overlap."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb
from pathlib import Path
from random import Random
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from weighted_orientation import (adjacency, checked_cycles, edge, fundamental_basis,
                                  orientations, profiles)


def small_profiles():
    rng = Random(63024)
    checked = 0
    for _ in range(150):
        vertices = range(rng.randint(2, 6))
        caps = {v: rng.randrange(4) for v in vertices}
        rows = [{v for v in vertices if rng.randrange(2)} or {rng.choice(vertices)}
                for _ in range(rng.randrange(7))]
        expected = set()
        for word in product(*rows):
            freq = Counter(word)
            if all(freq[v] <= caps[v] for v in freq):
                expected.add(tuple(sorted(freq.items())))
        emitted = [tuple(sorted(row.items())) for row in profiles(rows, caps)]
        assert len(emitted) == len(set(emitted))
        assert set(emitted) == expected
        checked += 1
    return checked


def brute_orientations(edges):
    graph = adjacency(edges)
    root = max(graph) + 1
    for root_edge in sorted(edges):
        a, b = root_edge
        rest = sorted(edges - {root_edge})
        for direction in product((False, True), repeat=len(rest)):
            arcs = {(root, a), (root, b)}
            arcs.update((v, u) if backwards else (u, v)
                        for (u, v), backwards in zip(rest, direction, strict=True))
            parents, children = defaultdict(set), defaultdict(set)
            for u, v in arcs:
                parents[v].add(u)
                children[u].add(v)
            if any((len(parents[v]) != 1 if len(graph[v]) == 1
                    else not parents[v] or not children[v]) for v in graph):
                continue
            reached = {root}
            unseen = set(graph)
            while ready := {v for v in unseen if parents[v] <= reached}:
                reached.update(ready)
                unseen.difference_update(ready)
            if not unseen:
                yield root_edge, frozenset(arcs)


def small_networks():
    data = json.loads((ROOT / "examples/nonbinary-theta.json").read_text())
    theta = {tuple(row) for row in data["edges"]}
    graph_cases = [
        {(0, 1)},
        {(0, v) for v in range(1, 6)},
        {(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)},
        {(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5), (2, 6)},
        {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4), (4, 5)},
        theta,
        theta | {(1, 9)},
        {(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (2, 3),
         (0, 6), (1, 7), (4, 8), (5, 9)},
    ]
    compared = 0
    for edges in graph_cases:
        expected = set(brute_orientations(edges))
        observed = [(e, frozenset(state[1])) for e, _, state in orientations(edges)]
        assert len(observed) == len(expected)
        assert set(observed) == expected
        compared += len(expected)
    replay = list(orientations(theta, data["basis"]))
    assert {(e, frozenset(state[1])) for e, _, state in replay} == set(brute_orientations(theta))
    excess_two = sum(excess == {1: 2} for _, excess, _ in replay)
    assert excess_two > 0
    return len(graph_cases), compared, excess_two


def boundary_inputs():
    assert list(profiles([set()], {})) == []
    assert list(profiles(({0}, set()), {0: 2})) == []
    data = json.loads((ROOT / "examples/nonbinary-theta.json").read_text())
    edges = data["edges"]
    reversed_edges = [(v, u) for u, v in reversed(edges)]
    assert list(orientations(edges, data["basis"])) == list(orientations(reversed_edges, data["basis"]))
    try:
        list(orientations(edges + [list(reversed(edges[0]))]))
    except ValueError:
        pass
    else:
        raise AssertionError("parallel edges were accepted as a simple graph")


def router_instance(rank):
    """Two binary port trees joined by r+1 paths, with one short path."""
    edges = set()
    vertices = 0
    length = 10 * rank

    def add_vertex():
        nonlocal vertices
        v = vertices
        vertices += 1
        return v

    def connect(a, b):
        edges.add(edge(a, b))

    def leaf_at(v):
        connect(v, add_vertex())

    def router():
        spine = [add_vertex() for _ in range(rank - 1)]
        for u, v in zip(spine, spine[1:]):
            connect(u, v)
        ports = []
        for i, v in enumerate(spine):
            for _ in range(1 + (i == 0) + (i + 1 == len(spine))):
                p = add_vertex()
                connect(v, p)
                leaf_at(p)
                ports.append(p)
        return ports

    routers = [router(), router()]
    paths = []
    for i, (u, v) in enumerate(zip(*routers, strict=True)):
        route = [u] + [add_vertex() for _ in range(length * (1 if i == 0 else 2) - 1)] + [v]
        for u, v in zip(route, route[1:]):
            connect(u, v)
        for w in route[1:-1]:
            leaf_at(w)
        paths.append({edge(u, v) for u, v in zip(route, route[1:])})
    return edges, paths, length


def overlap_checks():
    rows = []
    for rank in range(2, 8):
        edges, paths, length = router_instance(rank)
        basis = list(fundamental_basis(edges))
        assert len(tuple(checked_cycles(edges, basis))) == rank
        masks = [{edge(a, b) for a, b in zip(row, row[1:] + row[:1], strict=True)}
                 for row in basis]
        short_cycles = []
        for size in range(1, rank + 1):
            for family in combinations(masks, size):
                total = set()
                for mask in family:
                    total ^= mask
                if len(total) >= 4 * length:
                    continue
                # Any even-degree subgraph below the threshold must be one of the short cycles.
                assert paths[0] <= total
                (selected,) = (i for i, path in enumerate(paths[1:], 1) if path <= total)
                short_cycles.append(selected)
        assert sorted(short_cycles) == list(range(1, rank + 1))
        rows.append({"rank": rank, "short_basis_cycles": len(short_cycles)})

    common = set(range(5))
    exclusive = 3
    overlap_counts = []
    for rank in (2, 3, 4):
        row_sets = [common | set(range(5 + i * exclusive, 5 + (i + 1) * exclusive))
                    for i in range(rank)]
        cap = {v: 1 for v in set().union(*row_sets)}
        words = sum(len(set(word)) == rank for word in product(*row_sets))
        distinct = sum(1 for _ in profiles(row_sets, cap))
        assert distinct == sum(comb(rank, s) * comb(len(common), s) * exclusive ** (rank - s)
                               for s in range(rank + 1))
        overlap_counts.append({"rank": rank, "injective_words": words, "profiles": distinct})
    return rows, overlap_counts


if __name__ == "__main__":
    boundary_inputs()
    networks, oriented, weighted = small_networks()
    routers, overlap = overlap_checks()
    print(json.dumps({"profile_incidence_cases": small_profiles(), "graph_cases": networks,
                      "exhaustive_orientations": oriented, "theta_excess_two_orientations": weighted,
                      "binary_router_families": routers, "overlap_counts": overlap}, indent=2))
