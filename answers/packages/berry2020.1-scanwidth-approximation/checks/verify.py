"""Exhaustive small-DAG tests for the approximation reduction.

Topological orders are enumerated as a finite oracle for the two optima.
The polynomial-time layout backend cited in the manuscript is external.
"""

from itertools import combinations, permutations
from math import isqrt
from random import Random

from scan import canonical_parent, check_order, scan_order, scanwidth_of_order, storage, weak_components


def orders(vertices, arcs):
    for order in permutations(vertices):
        rank = {v: i for i, v in enumerate(order)}
        if all(rank[u] < rank[v] for u, v in arcs):
            yield order


def min_storage(vertices, arcs):
    return min(orders(vertices, arcs), key=lambda order: storage(arcs, order))


def degree(vertices, arcs):
    return max(sum(u == v for u, _ in arcs) for v in vertices)


def descendant_sets(parent):
    descendants = {v: {v} for v in parent}
    for v in parent:
        p = parent[v]
        while p is not None:
            descendants[p].add(v)
            p = parent[p]
    return descendants


def test_graph(vertices, arcs):
    topological = list(orders(vertices, arcs))
    k, witness = min((scanwidth_of_order(arcs, order), order) for order in topological)
    d = degree(vertices, arcs)
    c = min(storage(arcs, order) for order in topological)
    log = len(vertices).bit_length() - 1
    assert k <= c <= k + (k + d) * log

    if arcs and all(len(list(weak_components(vertices - {v}, arcs))) == 1 for v in vertices):
        assert d <= k**2

    if len(vertices - {head for _, head in arcs}) == 1:
        order = scan_order(vertices, arcs, min_storage)
        check_order(vertices, arcs, order)
        s = scanwidth_of_order(arcs, order)
        assert s <= k * (1 + (2 + isqrt(len(vertices))) * log)
        assert s <= k * (1 + (1 + d) * log)

    parent = canonical_parent(arcs, witness)
    descendants = descendant_sets(parent)
    assert sum(p is None for p in parent.values()) == 1
    assert all(u != v and v in descendants[u] for u, v in arcs)
    assert all(len(list(weak_components(part, arcs))) == 1 for part in descendants.values())
    assert max(sum(u not in s and v in s for u, v in arcs) for s in descendants.values()) == k

    def preorder(root):
        yield root
        for child in sorted((v for v in parent if parent[v] == root),
                            key=lambda v: (len(descendants[v]), v)):
            yield from preorder(child)

    ordered = tuple(preorder(next(v for v in parent if parent[v] is None)))
    check_order(vertices, arcs, ordered)
    assert storage(arcs, ordered) <= k + (k + d) * log


def main():
    seen = 0
    for n in range(1, 6):
        vertices = frozenset(range(n))
        potential = tuple(combinations(range(n), 2))
        for bits in range(1 << len(potential)):
            arcs = tuple(e for i, e in enumerate(potential) if bits & (1 << i))
            if len(list(weak_components(vertices, arcs))) == 1:
                test_graph(vertices, arcs)
                seen += 1

    rng = Random(20201203)
    vertices = frozenset(range(7))
    for _ in range(250):
        arcs = tuple((u, v) for u, v in combinations(range(7), 2) if rng.random() < 0.39)
        if len(list(weak_components(vertices, arcs))) == 1:
            test_graph(vertices, arcs)
            seen += 1

    vertices = frozenset(range(41))
    arcs = tuple((0, i) for i in range(1, 41))
    order = scan_order(vertices, arcs, min_storage)
    assert storage(arcs, order) == 40
    assert scanwidth_of_order(arcs, order) == 1
    print(f"Checked {seen} weakly connected DAGs and the 40-leaf star.")


if __name__ == "__main__":
    main()
