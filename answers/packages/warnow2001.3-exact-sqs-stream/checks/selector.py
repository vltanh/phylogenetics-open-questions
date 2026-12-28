"""Select the original SQS winner from a distance matrix and candidate trees."""

from dataclasses import dataclass
from itertools import combinations, groupby
from math import isfinite


@dataclass
class Counts:
    edges: int = 0
    quartets: int = 0
    candidate_queries: int = 0


def quartet_pairings(q, distance):
    a, b, c, d = q
    return (
        distance(a, b) + distance(c, d),
        distance(a, c) + distance(b, d),
        distance(a, d) + distance(b, c),
    )


def smallest_pairing(values):
    return min(range(3), key=values.__getitem__)


class TreeQuartets:
    """Unit-edge distance queries via Euler tour and a sparse minimum table."""

    def __init__(self, n, edges):
        adjacency = {i: [] for i in range(n)}
        for u, v in edges:
            adjacency.setdefault(u, []).append(v)
            adjacency.setdefault(v, []).append(u)
        if any(len(adjacency[i]) != 1 for i in range(n)):
            raise ValueError("leaf labels must be exactly 0 through n-1")
        if any(len(g) < 3 for u, g in adjacency.items() if u not in range(n)):
            raise ValueError("internal nodes must have degree at least three")

        first = {0: 0}
        depth = [0]
        stack = [(0, None, iter(adjacency[0]))]
        while stack:
            v, parent, neighbors = stack[-1]
            u = next(neighbors, None)
            if u is None:
                stack.pop()
                if stack:
                    depth.append(len(stack) - 1)
            elif u != parent:
                if u in first:
                    raise ValueError("the edges must form a tree")
                first[u] = len(depth)
                depth.append(len(stack))
                stack.append((u, v, iter(adjacency[u])))
        if len(adjacency) != len(first):
            raise ValueError("the edges must form a connected tree")

        self.first = first
        self.depth = depth
        self.table = [depth]
        size = 2
        while size <= len(depth):
            smaller = self.table[-1]
            half = size // 2
            self.table.append(
                [min(smaller[i], smaller[i + half]) for i in range(len(depth) - size + 1)]
            )
            size *= 2

    def distance(self, a, b):
        lo, hi = sorted((self.first[a], self.first[b]))
        scale = (hi - lo + 1).bit_length() - 1
        table = self.table[scale]
        lca_depth = min(table[lo], table[hi - (1 << scale) + 1])
        return self.depth[lo] + self.depth[hi] - 2 * lca_depth

    def display(self, q):
        values = quartet_pairings(q, self.distance)
        index = smallest_pairing(values)
        return index if values.count(values[index]) == 1 else None


def select(distances, candidates, infer=None):
    """Return the winning zero-based candidate index and work counts.

    Each candidate is a function taking a sorted four-tuple and returning 0, 1,
    2, or None for unresolved. The optional infer uses the same labels. Its
    default resolves empirical four-point ties by the first pairing.
    """
    if not candidates:
        raise ValueError("SQS needs at least one candidate")
    counts = Counts()
    n = len(distances)
    if any(len(row) != n for row in distances):
        raise ValueError("distances must form a square matrix")
    edges = []
    for u, v in combinations(range(n), 2):
        w = distances[u][v]
        if not isfinite(w) or w != distances[v][u]:
            raise ValueError("distances must be finite and symmetric")
        edges.append((w, u, v))
    if n < 4 or len(candidates) == 1:
        return 0, counts
    edges.sort()
    rank = [[len(edges)] * n for _ in range(n)]
    for position, (_, u, v) in enumerate(edges):
        rank[u][v] = rank[v][u] = position
    if infer is None:
        def infer(q):
            return smallest_pairing(quartet_pairings(q, lambda a, b: distances[a][b]))

    neighbors = [[] for _ in range(n)]
    active = list(range(len(candidates)))
    for _, batch in groupby(enumerate(edges), key=lambda indexed: indexed[1][0]):
        first_at_start = active[0]
        for position, (_, u, v) in batch:
            counts.edges += 1
            if len(neighbors[u]) > len(neighbors[v]):
                u, v = v, u
            common = [x for x in neighbors[u] if rank[v][x] < position]
            for x, y in combinations(common, 2):
                if rank[x][y] < position:
                    q = tuple(sorted((u, v, x, y)))
                    prediction = infer(q)
                    counts.quartets += 1
                    counts.candidate_queries += len(active)
                    active = [i for i in active if candidates[i](q) == prediction]
                    if not active:
                        return first_at_start, counts
            neighbors[u].append(v)
            neighbors[v].append(u)
        if len(active) == 1:
            return active[0], counts
    return active[0], counts
