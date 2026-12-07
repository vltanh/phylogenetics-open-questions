"""Construct a scan order from a supplied Minimum Storage backend."""

from collections import deque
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


def rooted_source(vertices, arcs):
    children = {v: [] for v in vertices}
    indegree = dict.fromkeys(vertices, 0)
    for tail, head in arcs:
        if tail not in vertices or head not in vertices:
            raise ValueError("every arc endpoint must be a vertex")
        children[tail].append(head)
        indegree[head] += 1
    if len(set(arcs)) != len(arcs):
        raise ValueError("parallel arcs are outside the simple DAG model")
    roots = [v for v, degree in indegree.items() if degree == 0]
    if len(roots) != 1:
        raise ValueError("expected a DAG with one source")
    queue = deque(roots)
    visited = 0
    while queue:
        visited += 1
        for child in children[queue.popleft()]:
            indegree[child] -= 1
            if indegree[child] == 0:
                queue.append(child)
    if visited != len(vertices):
        raise ValueError("expected an acyclic graph")
    return roots[0]


def scan_order(vertices, arcs, storage_backend: StorageBackend):
    """Return a tail-first order whose suffix components give the scan sets.

    The backend is called on each nontrivial block. Its output must be
    topological. The approximation bound uses Anand's Theorem 6.1 backend.
    """
    vertices, arcs = frozenset(vertices), tuple(arcs)
    root = rooted_source(vertices, arcs)
    order = []
    pending = [(vertices, arcs, root, False)]
    while pending:
        part, edges, source, omit_source = pending.pop()
        if len(part) == 1:
            if not omit_source:
                order.append(source)
            continue
        for vertex in sorted(part):
            components = list(weak_components(part - {vertex}, edges))
            if len(components) > 1:
                upper = next((comp for comp in components if source in comp), frozenset())
                upper_part = upper | {vertex}
                pending.extend(
                    (comp | {vertex}, induced(edges, comp | {vertex}), vertex, True)
                    for comp in reversed(components) if comp != upper
                )
                pending.append((upper_part, induced(edges, upper_part), source, omit_source))
                break
        else:
            local = list(storage_backend(part, edges))
            check_order(part, edges, local)
            order.extend(local[1:] if omit_source else local)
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
    children = {v: set() for v in order}
    for tail, head in arcs:
        children[tail].add(head)
    for i, v in enumerate(order):
        suffix = order[i + 1:]
        for component in weak_components(set(suffix), arcs):
            if children[v] & component:
                leader = next(w for w in suffix if w in component)
                parent[leader] = v
    return parent
