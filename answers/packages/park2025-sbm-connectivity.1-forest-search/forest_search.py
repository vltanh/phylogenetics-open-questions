"""Reference sampler for connected partitions with a positive rational score."""

from fractions import Fraction
from math import comb, prod
from random import Random


def components(n, edges):
    """Vertex and component data from a forest or a general edge list."""
    parent = list(range(n))

    def root(vertex):
        while parent[vertex] != vertex:
            parent[vertex] = parent[parent[vertex]]
            vertex = parent[vertex]
        return vertex

    for u, v in edges:
        parent[root(u)] = root(v)

    labels = [root(vertex) for vertex in range(n)]
    groups = {}
    for vertex, label in enumerate(labels):
        groups.setdefault(label, []).append(vertex)
    return labels, tuple(sorted(tuple(block) for block in groups.values()))


def count_trees(block, edges):
    """Kirchhoff's determinant, evaluated by fraction-free elimination."""
    if len(block) == 1:
        return 1
    index = {vertex: position for position, vertex in enumerate(block)}
    matrix = [[0] * len(block) for _ in block]
    for u, v in edges:
        if u in index and v in index:
            i, j = index[u], index[v]
            matrix[i][i] += 1
            matrix[j][j] += 1
            matrix[i][j] -= 1
            matrix[j][i] -= 1
    matrix = [row[:-1] for row in matrix[:-1]]
    previous = 1
    for k in range(len(matrix) - 1):
        pivot = matrix[k][k]
        if pivot == 0:
            return 0
        for i in range(k + 1, len(matrix)):
            for j in range(k + 1, len(matrix)):
                matrix[i][j] = (pivot * matrix[i][j] - matrix[i][k] * matrix[k][j]) // previous
        previous = pivot
    return matrix[-1][-1]


class ConnectedForestSearch:
    """The real-edge indices come before the auxiliary element indices."""

    def __init__(self, n, edges, lower, upper, score, rng=None):
        self.n = n
        self.edges = tuple(sorted({tuple(sorted(edge)) for edge in edges}))
        if any(not 0 <= u < v < n for u, v in self.edges):
            raise ValueError("expected real edges between distinct vertex labels in range")
        _, host_blocks = components(n, self.edges)
        if not 1 <= len(host_blocks) <= lower <= upper <= n:
            raise ValueError("expected a feasible block count interval")
        self.lower = lower
        self.rank = n - lower
        self.aux_count = upper - lower
        self.ground = range(len(self.edges) + self.aux_count)
        self.score = score
        self.rng = rng if rng is not None else Random()

    def real_edges(self, state):
        return [self.edges[i] for i in state if i < len(self.edges)]

    def partition(self, state):
        return components(self.n, self.real_edges(state))[1]

    def completions(self, remaining):
        roots, _ = components(self.n, self.real_edges(remaining))
        real = [i for i, (u, v) in enumerate(self.edges) if roots[u] != roots[v]]
        auxiliary = [i for i in self.ground if i >= len(self.edges) and i not in remaining]
        return real + auxiliary

    def initial(self):
        state = set()
        for _ in range(self.rank):
            state.add(self.completions(state)[0])
        return frozenset(state)

    def fiber_count(self, partition):
        return comb(self.aux_count, len(partition) - self.lower) * prod(
            count_trees(block, self.edges) for block in partition
        )

    def lifted_weight(self, state):
        part = self.partition(state)
        weight = Fraction(self.score(part))
        if weight <= 0:
            raise ValueError("partition scores must be positive")
        return weight / self.fiber_count(part)

    def transition(self, state):
        if not state:
            return state
        remaining = state - {self.rng.choice(sorted(state))}
        next_state = remaining | {self.rng.choice(self.completions(remaining))}
        if self.partition(state) == self.partition(next_state):
            return next_state
        ratio = self.lifted_weight(next_state) / self.lifted_weight(state)
        if ratio >= 1 or self.rng.randrange(ratio.denominator) < ratio.numerator:
            return next_state
        return state

    def search(self, steps):
        state = self.initial()
        best = self.partition(state)
        for _ in range(steps):
            state = self.transition(state)
            candidate = self.partition(state)
            if self.score(candidate) > self.score(best):
                best = candidate
        return best
