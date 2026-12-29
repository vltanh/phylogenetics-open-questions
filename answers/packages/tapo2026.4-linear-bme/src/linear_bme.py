"""Exact greedy BME with one cached balanced distance per edge."""

from collections.abc import Callable, Sequence
from fractions import Fraction

Distance = Callable[[int, int], int | Fraction | float]
Edge = tuple[int, int]


def edge(a: int, b: int) -> Edge:
    return (a, b) if a < b else (b, a)


class GreedyBME:
    """Complete symmetric data from a read-only random-access distance callback.

    Vertices 0 through n-1 are tips in the chosen order. Internal vertex
    labels start at n. Ties use the lexicographically least pair of endpoint indices, with
    the smaller index first in each pair.
    """

    def __init__(self, n: int, distance: Distance):
        if n < 3:
            raise ValueError("at least three taxa are required")
        self.n = n
        self.size = 3
        self.distance = distance
        self.adjacency = {0: {n}, 1: {n}, 2: {n}, n: {0, 1, 2}}
        ab, ac, bc = (Fraction(distance(i, j)) for i, j in ((0, 1), (0, 2), (1, 2)))
        self.loads = {(0, n): (ab + ac) / 2, (1, n): (ab + bc) / 2, (2, n): (ac + bc) / 2}
        self.cross_reads = 0

    def traversal(self, root: int, blocked: int | None = None):
        """Return parent pointers and an order in which parents precede children."""
        parents = {root: blocked}
        order = [root]
        for vertex in order:
            for child in self.adjacency[vertex]:
                if child != parents[vertex]:
                    parents[child] = vertex
                    order.append(child)
        return parents, order

    def new_tip_averages(self, row: Sequence[Fraction]) -> dict[Edge, Fraction]:
        """The ordered key (u, v) stores the average on the u-side of uv."""
        parents, order = self.traversal(self.n)
        directed = {}
        for vertex in reversed(order[1:]):
            parent = parents[vertex]
            if vertex < self.n:
                directed[vertex, parent] = row[vertex]
            else:
                directed[vertex, parent] = sum(
                    directed[child, vertex]
                    for child in self.adjacency[vertex]
                    if child != parent
                ) / 2
        for vertex in order:
            for child in self.adjacency[vertex]:
                if child != parents[vertex]:
                    directed[vertex, child] = sum(
                        directed[neighbor, vertex]
                        for neighbor in self.adjacency[vertex]
                        if neighbor != child
                    ) / 2
        return directed

    def side_weights(self, root: int, blocked: int):
        parents, order = self.traversal(root, blocked)
        weights = {root: Fraction(1)}
        for vertex in order[1:]:
            weights[vertex] = weights[parents[vertex]] / 2
        tips = [vertex for vertex in order if vertex < self.n]
        return parents, order, weights, tips

    def step(self) -> Edge:
        """Choose an edge, insert the next tip and update the edge loads."""
        if self.size == self.n:
            raise ValueError("all taxa have already been inserted")
        tip = self.size
        row = [Fraction(self.distance(old, tip)) for old in range(tip)]
        directed = self.new_tip_averages(row)
        u, v = min(
            self.loads,
            key=lambda e: (directed[e] + directed[e[1], e[0]] - self.loads[e], e),
        )
        old_split_load = self.loads[u, v]
        side_u = self.side_weights(u, v)
        side_v = self.side_weights(v, u)
        weights_u, tips_u = side_u[2:]
        weights_v, tips_v = side_v[2:]

        crossed = {old: Fraction(0) for old in range(tip)}
        for a in tips_u:
            for b in tips_v:
                i, j = edge(a, b)
                value = weights_u[a] * weights_v[b] * Fraction(self.distance(i, j))
                crossed[a] += value
                crossed[b] += value
        self.cross_reads += len(tips_u) * len(tips_v)

        for parents, order, weights, tips in (side_u, side_v):
            change = {vertex: Fraction(0) for vertex in order}
            for old in tips:
                change[old] = (weights[old] * row[old] - crossed[old]) / 2
            for vertex in reversed(order[1:]):
                parent = parents[vertex]
                self.loads[edge(vertex, parent)] += change[vertex]
                change[parent] += change[vertex]

        del self.loads[u, v]
        new_vertex = self.n + tip - 2
        for a, b in ((u, v), (v, u)):
            self.adjacency[a].remove(b)
            self.adjacency[a].add(new_vertex)
            self.loads[edge(a, new_vertex)] = (old_split_load + directed[a, b]) / 2
        self.adjacency[new_vertex] = {u, v, tip}
        self.adjacency[tip] = {new_vertex}
        self.loads[edge(tip, new_vertex)] = (directed[u, v] + directed[v, u]) / 2
        self.size += 1
        return u, v

    def fit_lengths(self, *, neg_as_zero: bool = False) -> dict[Edge, Fraction]:
        """Return the balanced least-squares edge lengths."""
        lengths = {}
        for (u, v), load in self.loads.items():
            length = load
            for a, b in ((u, v), (v, u)):
                if a >= self.n:
                    adjacent_load = sum(
                        self.loads[edge(a, child)] for child in self.adjacency[a] if child != b
                    )
                    length -= (adjacent_load - load) / 2
            lengths[u, v] = max(Fraction(0), length) if neg_as_zero else length
        return lengths


def grow_bme(n: int, distance: Distance, *, neg_as_zero: bool = False):
    """Return the adjacency lists and exact (optionally projected) edge lengths."""
    tree = GreedyBME(n, distance)
    while tree.size < n:
        tree.step()
    return tree.adjacency, tree.fit_lengths(neg_as_zero=neg_as_zero)
