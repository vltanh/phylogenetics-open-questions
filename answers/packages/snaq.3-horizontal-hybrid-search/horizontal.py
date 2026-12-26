"""Screen every edge of a simple, binary, semidirected level-one network."""

from collections.abc import Iterable, Iterator, Sequence
from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Cactus:
    """Vertices are 0..order-1. Each marked edge is listed parent first."""

    order: int
    edges: tuple[tuple[int, int], ...]
    incoming: frozenset[int]

    def adjacency(self) -> list[list[tuple[int, int]]]:
        adjacency = [[] for _ in range(self.order)]
        for edge, (u, v) in enumerate(self.edges):
            adjacency[u].append((v, edge))
            adjacency[v].append((u, edge))
        return adjacency


def bridges(adjacency: list[list[tuple[int, int]]]) -> set[int]:
    """Iterative discovery/low-link traversal for a connected simple graph."""
    order = len(adjacency)
    entered = [-1] * order
    entered[0] = 0
    low = [0] * order
    parent: list[tuple[int, int] | None] = [None] * order
    clock = 1
    result = set()
    stack = [(0, iter(adjacency[0]))]
    while stack:
        u, neighbors = stack[-1]
        next_edge = next(neighbors, None)
        if next_edge is None:
            stack.pop()
            if parent[u] is not None:
                v, edge = parent[u]
                low[v] = min(low[v], low[u])
                if entered[v] < low[u]:
                    result.add(edge)
            continue
        v, edge = next_edge
        if parent[u] == (v, edge):
            continue
        if entered[v] >= 0:
            low[u] = min(low[u], entered[v])
            continue
        parent[v] = (u, edge)
        entered[v] = low[v] = clock
        clock += 1
        stack.append((v, iter(adjacency[v])))
    return result


def horizontal_roots(graph: Cactus) -> tuple[int, ...]:
    """Return indices of all admissible root edges in input order, in linear time.

    The input must have only degree-one and degree-three vertices, with
    vertex-disjoint simple cycles. Each cycle has exactly two incoming arcs,
    ending at the same hybrid. The other edges are unmarked.
    """
    adjacency = graph.adjacency()
    cuts = bridges(adjacency)
    blob = [-1] * graph.order
    count = 0
    for u in range(graph.order):
        if blob[u] >= 0:
            continue
        blob[u] = count
        pending = [u]
        while pending:
            v = pending.pop()
            for neighbor, edge in adjacency[v]:
                if edge not in cuts and blob[neighbor] < 0:
                    blob[neighbor] = count
                    pending.append(neighbor)
        count += 1

    tree: list[list[int]] = [[] for _ in range(count + len(cuts))]
    midpoints = {}
    external = {}
    for edge in cuts:
        u, v = graph.edges[edge]
        x, y = blob[u], blob[v]
        middle = count + len(midpoints)
        midpoints[edge] = middle
        for vertex, endpoint in ((u, x), (v, y)):
            external[vertex] = middle
            tree[endpoint].append(middle)
            tree[middle].append(endpoint)

    parent = [-1] * len(tree)
    first = [0] * len(tree)
    after = [0] * len(tree)
    clock = 0
    stack = [(0, False)]
    while stack:
        v, leaving = stack.pop()
        if leaving:
            after[v] = clock
        else:
            first[v] = clock
            clock += 1
            stack.append((v, True))
            for child in tree[v]:
                if child != parent[v]:
                    parent[child] = v
                    stack.append((child, False))

    difference = [0] * (len(tree) + 1)

    def forbid(lo: int, hi: int) -> None:
        difference[lo] += 1
        difference[hi] -= 1

    ports = {v for edge in graph.incoming for v in graph.edges[edge]}
    for v in ports:
        cycle, middle = blob[v], external[v]
        if parent[middle] == cycle:
            forbid(first[middle], after[middle])
        else:
            forbid(0, first[cycle])
            forbid(after[cycle], len(tree))

    blocked = 0
    for i in range(len(tree)):
        blocked += difference[i]
        difference[i] = blocked
    return tuple(
        edge
        for edge, (u, _) in enumerate(graph.edges)
        if edge not in graph.incoming
        and difference[first[midpoints.get(edge, blob[u])]] == 0
    )


def restricted_grid(
    graphs: Iterable[Cactus],
    lengths: Sequence[float],
    inheritances: Sequence[float],
) -> Iterator[tuple[Cactus, int, tuple[float, ...], tuple[float, ...]]]:
    """Yield physical zero-arc candidates for a root-invariant score.

    The last tuple gives the first marked arc's probability at hybrids in
    increasing vertex order. Its partner has the complementary probability.
    """
    for graph in graphs:
        roots = horizontal_roots(graph)
        if not roots:
            continue
        hybrid_count = len({graph.edges[e][1] for e in graph.incoming})
        ordinary_count = len(graph.edges) - len(graph.incoming)
        for ordinary in product(lengths, repeat=ordinary_count):
            values = iter(ordinary)
            full = tuple(
                0.0 if edge in graph.incoming else next(values)
                for edge in range(len(graph.edges))
            )
            for gamma in product(inheritances, repeat=hybrid_count):
                yield graph, roots[0], full, gamma
