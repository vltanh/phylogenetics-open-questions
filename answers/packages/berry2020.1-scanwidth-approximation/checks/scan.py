"""Construct a scan order from a supplied Minimum Storage backend."""

from collections.abc import Callable, Iterable
from typing import TypeAlias

Vertices: TypeAlias = frozenset[int]
Arcs: TypeAlias = tuple[tuple[int, int], ...]
StorageBackend: TypeAlias = Callable[[Vertices, Arcs], Iterable[int]]


def weak_components(vertices, arcs):
    neighbors = {v: set() for v in vertices}
    for tail, head in arcs:
        if tail in vertices and head in vertices:
            neighbors[tail].add(head)
            neighbors[head].add(tail)
    unseen = set(vertices)
    while unseen:
        root = min(unseen)
        unseen.remove(root)
        todo = [root]
        component = {root}
        while todo:
            adjacent = neighbors[todo.pop()] & unseen
            todo.extend(adjacent)
            unseen.difference_update(adjacent)
            component.update(adjacent)
        yield frozenset(component)


def check_order(vertices, arcs, order):
    rank = {v: i for i, v in enumerate(order)}
    if len(order) != len(vertices) or set(order) != vertices:
        raise ValueError("the order must list every vertex once")
    if any(rank[tail] >= rank[head] for tail, head in arcs):
        raise ValueError("the order must list every tail before its head")


def scan_order(vertices, arcs, storage_backend: StorageBackend):
    """Return a tail-first order whose suffixes give the scan sets.

    The backend is called once on each block. Its output must be topological.
    The theorem's performance bound applies with the approximation backend
    in Anand, Theorem 6.1.
    """
    vertices, arcs = frozenset(vertices), tuple(arcs)
    incoming = {head for _, head in arcs}
    roots = vertices - incoming
    if len(roots) != 1:
        raise ValueError("expected a rooted DAG")

    def solve(part, edges, root):
        if len(part) == 1:
            return [root]
        for vertex in sorted(part):
            components = list(weak_components(part - {vertex}, edges))
            if len(components) <= 1:
                continue
            upper = next((comp for comp in components if root in comp), frozenset())
            upper_part = upper | {vertex}
            order = solve(upper_part, induced(edges, upper_part), root)
            for comp in components:
                if comp != upper:
                    lower_part = comp | {vertex}
                    order.extend(solve(lower_part, induced(edges, lower_part), vertex)[1:])
            return order
        order = list(storage_backend(part, edges))
        check_order(part, edges, order)
        return order

    order = solve(vertices, arcs, next(iter(roots)))
    check_order(vertices, arcs, order)
    return order


def induced(arcs, vertices):
    return tuple((u, v) for u, v in arcs if u in vertices and v in vertices)


def cut_size(arcs, suffix):
    return sum(u not in suffix and v in suffix for u, v in arcs)


def storage(arcs, order):
    return max(cut_size(arcs, set(order[i:])) for i in range(len(order) + 1))


def scanwidth_of_order(arcs, order):
    return max(
        cut_size(arcs, next(c for c in weak_components(set(order[i:]), arcs) if v in c))
        for i, v in enumerate(order)
    )


def canonical_parent(arcs, order):
    """Return a dict mapping each vertex to its parent, with None at the root."""
    parent = dict.fromkeys(order)
    for i, v in enumerate(order):
        for component in weak_components(set(order[i + 1:]), arcs):
            leader = next(w for w in order[i + 1:] if w in component)
            neighbors = {b for a, b in arcs if a == v}
            if neighbors & component:
                parent[leader] = v
    return parent
