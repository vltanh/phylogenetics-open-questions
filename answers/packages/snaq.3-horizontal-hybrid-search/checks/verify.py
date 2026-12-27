"""Independent orientation-and-acyclicity check, plus grid invariants."""

import json
import random
import sys
from collections import deque
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from horizontal import Cactus, horizontal_roots, restricted_grid


def oracle(graph, root_edge):
    """Construct rooted orientation via unmarked forest, then identify equal ages."""
    n = graph.order
    root = n
    forest = [[] for _ in range(n + 1)]
    arrows = []
    incoming = []
    hybrid_nodes = {graph.edges[e][1] for e in graph.incoming}

    def join(u, v):
        forest[u].append(v)
        forest[v].append(u)

    for i, (u, v) in enumerate(graph.edges):
        if i == root_edge:
            join(root, u)
            if i in graph.incoming:
                incoming.append((root, v))
            else:
                join(root, v)
        elif i in graph.incoming:
            incoming.append((u, v))
        else:
            join(u, v)

    marked = set()
    for source in hybrid_nodes | {root}:
        if source in marked:
            return False
        marked.add(source)
        stack = [(source, None)]
        while stack:
            u, parent = stack.pop()
            for v in forest[u]:
                if v == parent:
                    continue
                if v in marked:
                    return False
                marked.add(v)
                arrows.append((u, v))
                stack.append((v, u))
    if len(marked) < n + 1:
        return False

    representative = list(range(n + 1))

    def current(vertex):
        while representative[vertex] != vertex:
            vertex = representative[vertex]
        return vertex

    for u, v in incoming:
        representative[current(u)] = current(v)

    classes = {current(v) for v in range(n + 1)}
    after = {v: [] for v in classes}
    degree = dict.fromkeys(classes, 0)
    for u, v in arrows:
        u, v = current(u), current(v)
        after[u].append(v)
        degree[v] += 1
    queue = deque(v for v in classes if degree[v] == 0)
    visited = 0
    while queue:
        visited += 1
        for v in after[queue.popleft()]:
            degree[v] -= 1
            if degree[v] == 0:
                queue.append(v)
    return visited == len(classes)


def from_blob_tree(arcs, cycle_centres, rng):
    neighbors = [[] for _ in range(len(arcs) + 1)]
    for u, v in arcs:
        neighbors[u].append(v)
        neighbors[v].append(u)
    edges = []
    marked = set()
    ports = {}
    order = 0
    for u, nbrs in enumerate(neighbors):
        if u not in cycle_centres:
            assert len(nbrs) in (1, 3)
            for v in nbrs:
                ports[u, v] = order
            order += 1
            continue
        cycle = list(range(order, order + len(nbrs)))
        order += len(nbrs)
        for v, port in zip(nbrs, cycle, strict=True):
            ports[u, v] = port
        # The first port is the hybrid. Its adjacent cycle arcs end at it.
        for i, (a, b) in enumerate(zip(cycle, cycle[1:] + cycle[:1], strict=True)):
            if i == 0:
                a, b = b, a
            if b == cycle[0]:
                marked.add((a, b))
            edges.append((a, b))
    for u, v in arcs:
        edges.append((ports[u, v], ports[v, u]))
    rng.shuffle(edges)
    return Cactus(order, tuple(edges), frozenset(i for i, edge in enumerate(edges) if edge in marked))


def random_case(rng):
    tree_edges = [(0, 1)]
    leaves = [0, 1]
    centres = set()
    for _ in range(rng.randrange(1, 15)):
        u = rng.choice(leaves)
        leaves.remove(u)
        use_cycle = rng.random() < 0.65
        if use_cycle:
            centres.add(u)
        q = rng.randint(3, 7) if use_cycle else 3
        for _ in range(q - 1):
            v = len(tree_edges) + 1
            tree_edges.append((u, v))
            leaves.append(v)
    return from_blob_tree(tree_edges, centres, rng)


def one_cycle(size):
    return Cactus(2 * size,
                  ((1, 0), (size - 1, 0))
                  + tuple((u, u + 1) for u in range(1, size - 1))
                  + tuple((u, size + u) for u in range(size)),
                  frozenset((0, 1)))


def invalid_inputs():
    tri = one_cycle(3)
    malformed = [
        Cactus(0, (), frozenset()),
        Cactus(2, ((0, 0),), frozenset()),
        Cactus(2, ((0, 1), (1, 0)), frozenset()),
        Cactus(2, ((0, 1),), frozenset({1})),
        Cactus(2, ((0, 1),), frozenset({0})),
        Cactus(4, ((0, 1), (2, 3)), frozenset()),
        Cactus(6, tri.edges, frozenset({0})),
        Cactus(6, tri.edges, frozenset({0, 2})),
        Cactus(4, ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)), frozenset()),
    ]
    for net in malformed:
        try:
            horizontal_roots(net)
        except ValueError:
            continue
        raise AssertionError(net)
    for lengths, gamma in (([], [0.1]), ([0], [0.2]), ([0.5], [-0.1]), ([0.3], [float("nan")])):
        try:
            list(restricted_grid([tri], lengths, gamma))
        except ValueError:
            continue
        raise AssertionError((lengths, gamma))


def main():
    invalid_inputs()
    rng = random.Random(326004)
    triangle = one_cycle(3)
    square = one_cycle(4)
    pentagon = one_cycle(5)
    assert horizontal_roots(triangle) == (2,)
    assert horizontal_roots(square) == (2, 3, 6)
    assert horizontal_roots(pentagon) == (2, 3, 4, 7, 8)
    two_triangles = from_blob_tree([(0, 1), (1, 2), (1, 3), (0, 4), (0, 5)], {0, 1}, rng)
    assert horizontal_roots(two_triangles) == ()
    minimal = Cactus(2, ((0, 1),), frozenset())
    assert horizontal_roots(minimal) == (0,)

    mixed = [triangle, square, pentagon, two_triangles, minimal]
    mixed.extend(random_case(rng) for _ in range(750))
    root_tests = 0
    for graph in mixed:
        exact = tuple(e for e in range(len(graph.edges)) if oracle(graph, e))
        assert horizontal_roots(graph) == exact
        root_tests += len(graph.edges)

    grid_count = 0
    for graph, root, lengths, gamma in restricted_grid(
            [two_triangles, triangle, square], [0.25, 0.5], [0.2, 0.6]):
        assert oracle(graph, root)
        assert all((x == 0.0) == (i in graph.incoming) for i, x in enumerate(lengths))
        assert len(gamma) == 1 and 0 < gamma[0] < 1
        grid_count += 1
    assert grid_count == 2 * (2 ** 4 + 2 ** 6)
    print(json.dumps({"graphs": len(mixed), "root_edges_tested": root_tests,
                      "model_candidates_tested": grid_count}, indent=2))


if __name__ == "__main__":
    main()
