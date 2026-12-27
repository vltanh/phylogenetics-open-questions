"""Compare the assignment with direct enumeration and check the overlay."""

from itertools import combinations, product, permutations
import json
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "implementation"))
from align import Network, align, minimum_assignment, overlay
from example import example


def set_partitions(taxa):
    if not taxa:
        yield ()
        return
    first, *suffix = taxa
    for k in range(len(suffix) + 1):
        for other in combinations(suffix, k):
            block = (first, *other)
            tail = tuple(x for x in suffix if x not in other)
            yield from ((block, *partition) for partition in set_partitions(tail))


def rooted_trees(taxa):
    if len(taxa) == 1:
        yield taxa[0]
    else:
        for partition in set_partitions(taxa):
            if len(partition) > 1:
                yield from product(*(rooted_trees(block) for block in partition))


def build(tree, taxa):
    arcs = set()

    def visit(branch, path):
        if isinstance(branch, int):
            return branch
        for i, child in enumerate(branch):
            arcs.add((path, visit(child, (*path, i))))
        return path

    visit(tree, ())
    return Network.from_arcs(arcs, {i: i for i in taxa})


def rename(network):
    vertices = {v: f"node {i}" for i, v in enumerate(reversed(network.order))}
    return Network.from_arcs(((vertices[u], vertices[v]) for u, v in network.arcs),
                             {vertices[v]: label for label, v in network.leaves.items()})


def brute(first, second, gap):
    labels = tuple(first.leaves)
    left, right = first.mu(labels), second.mu(labels)

    def cost(u, v):
        return min(2 * gap, sum(abs(a - b) for a, b in zip(left[u], right[v])))

    a = [v for v in first.order if v != first.root and v not in first.leaves.values()]
    b = [v for v in second.order if v != second.root and v not in second.leaves.values()]

    def choose(i, unused):
        if i == len(a):
            yield gap * len(unused)
        else:
            for rest in choose(i + 1, unused):
                yield gap + rest
            for v in unused:
                for rest in choose(i + 1, unused - {v}):
                    yield cost(a[i], v) + rest

    return cost(first.root, second.root) + min(choose(0, set(b)))


def check_overlay(first, second, score, matching, gap):
    assert len(set(matching.values())) == len(matching)
    assert matching[first.root] == second.root
    assert all(matching[v] == second.leaves[k] for k, v in first.leaves.items())
    a, b = first.mu(tuple(first.leaves)), second.mu(tuple(first.leaves))
    cost = gap * (len(a) + len(b) - 2 * len(matching)) + sum(
        min(2 * gap, sum(abs(x - y) for x, y in zip(a[u], b[v])))
        for u, v in matching.items()
    )
    assert score == cost
    vertices, arcs, _, left_id, right_id = overlay(first, second, matching)
    for side, graph, mapping in [(1, first, left_id), (2, second, right_id)]:
        assert {i for i, flag in vertices.items() if flag & side} == set(mapping.values())
        assert {edge for edge, flag in arcs.items() if flag & side} == {
            (mapping[u], mapping[v]) for u, v in graph.arcs
        }
    if score == 0:
        assert all(flag == 3 for flag in vertices.values())
        assert all(flag == 3 for flag in arcs.values())


def check_assignment():
    rng = Random(100)
    for n in range(1, 7):
        for _ in range(20):
            matrix = [[rng.randrange(30) for _ in range(n)] for _ in range(n)]
            optimum = min(sum(matrix[i][j] for i, j in enumerate(p))
                          for p in permutations(range(n)))
            result = minimum_assignment(matrix)
            assert sorted(result) == list(range(n))
            assert optimum == sum(matrix[i][j] for i, j in enumerate(result))


def main():
    pairs = 0
    triangles = 0
    check_assignment()
    for n in range(1, 5):
        taxa = tuple(range(1, n + 1))
        family = [build(tree, taxa) for tree in rooted_trees(taxa)]
        if n == 4:
            left, right = example()
            with_h = Network.from_arcs([
                ("root", "x"), ("root", "y"), ("x", "a"), ("x", "b"),
                ("x", "hybrid"), ("y", "c"), ("y", "hybrid"), ("hybrid", "d"),
            ], {"a": 1, "d": 2, "b": 3, "c": 4})
            operation, _, _ = with_h.reduced(tuple(with_h.leaves))
            assert operation[0] == "H"
            family.extend([left, rename(left), with_h])
            score, matching = align(left, right, 2)
            graph = overlay(left, right, matching)
            assert score == 8
            assert set(graph[1].values()) == {1, 2, 3}
        for network in family:
            value, matching = align(network, rename(network))
            assert value == 0
            check_overlay(network, rename(network), value, matching, 1)
        for gap in (1, 2, 3):
            distances = {}
            for i, first in enumerate(family):
                for j, second in enumerate(family):
                    value, matching = align(first, second, gap)
                    assert value == brute(first, second, gap)
                    check_overlay(first, second, value, matching, gap)
                    distances[i, j] = value
                    pairs += 1
            for i, j, k in product(range(len(family)), repeat=3):
                assert distances[i, j] == distances[j, i]
                assert distances[i, j] <= distances[i, k] + distances[k, j]
                triangles += 1
    print(json.dumps({"assignment_matrices": 120, "exact_network_pairs": pairs,
                      "triangle_checks": triangles, "overlay_example_score": 8}, indent=2))


if __name__ == "__main__":
    main()
