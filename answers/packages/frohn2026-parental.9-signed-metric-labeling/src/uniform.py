"""Nonnegative three-label metric labeling for PPS and signed binary energies."""

from dataclasses import dataclass
from itertools import product

from instances import topology

ZERO, ONE = -1, -2
LABELS = range(3)


def color(z, v):
    """Read a graph vertex or an inline constant."""
    return z[v] if v >= 0 else -v - 1


class Metric:
    """Uniform label distances with nonnegative integral unary and edge costs."""

    def __init__(self):
        self.unary = [[0, 0, 0]]
        self.edges = {}
        self.paths = []

    def vertex(self, costs=(0, 0, 0)):
        self.unary.append(list(costs))
        return len(self.unary) - 1

    def penalty(self, a, forbidden, weight):
        if a >= 0:
            self.unary[a][forbidden] += weight
        elif color((), a) == forbidden:
            for j in LABELS:
                self.unary[0][j] += weight

    def connect(self, a, b, weight):
        if a == b:
            return
        u, v = sorted((a, b))
        if u < 0:
            for j in LABELS:
                if j != color((), u):
                    self.penalty(v, j, weight)
        else:
            self.edges[u, v] = self.edges.get((u, v), 0) + weight

    def repel(self, a, b, weight):
        for u, v in ((a, b), (b, a)):
            self.penalty(u, 2, 4 * weight)
            i = self.vertex((4 * weight, 0, 0))
            j = self.vertex((0, 4 * weight, 0))
            self.paths.append((u, v, i, j))
            self.connect(u, i, weight)
            self.connect(i, j, weight)
            self.connect(j, v, weight)

    def complete_paths(self, z):
        """Choose an optimal path interior for each ordered pair of binary ends."""
        for u, v, i, j in self.paths:
            z[i], z[j] = (1, 0) if (color(z, u), color(z, v)) == (1, 0) else (2, 2)
        return z

    def value(self, z):
        if len(z) != len(self.unary) or any(c not in LABELS for c in z):
            raise ValueError("a coloring must specify a label in {0,1,2} at every vertex")
        return (sum(cost[c] for cost, c in zip(self.unary, z, strict=True))
                + sum(w for (u, v), w in self.edges.items() if z[u] != z[v]))


@dataclass
class Cover:
    metric: Metric
    visible: dict
    correction: int

    def extend(self, x):
        z = [0] * len(self.metric.unary)
        for v, i in self.visible.items():
            z[i] = x[v]
        return self.metric.complete_paths(z)

    def bits(self, z):
        return {v: int(z[i] == 1) for v, i in self.visible.items()}


def ternary_cover(energy):
    """Build a pointwise realization. The signed value equals correction plus metric cost."""
    graph = Metric()
    visible = {}
    correction = energy.constant
    for v, (a, b) in energy.unary.items():
        shift = min(a, b)
        correction += shift
        visible[v] = graph.vertex((a - shift, b - shift, a - shift))
    for (u, v), w in energy.edge.items():
        if w < 0:
            graph.repel(visible[u], visible[v], -w)
            correction += 4 * w
        elif w:
            graph.connect(visible[u], visible[v], w)
    return Cover(graph, visible, correction)


@dataclass(frozen=True)
class Row:
    lhs: tuple
    rhs: tuple
    inequality: bool = False

    def compile(self, graph, weight):
        spare = tuple(graph.vertex() for _ in self.rhs) if self.inequality else ()
        left = self.lhs + (spare if self.inequality else (ZERO,) * len(self.rhs))
        right = (ZERO,) * len(self.lhs) + self.rhs
        for i, j in product(range(len(left)), repeat=2):
            graph.connect(left[i], right[j], 2 * weight)
            graph.repel(left[i], left[j], weight)
            graph.repel(right[i], right[j], weight)
        return spare

    def residual(self, z):
        return (sum(color(z, i) == 1 for i in self.lhs)
                - sum(color(z, i) == 1 for i in self.rhs))


class Uniform:
    """Compile a rooted binary PPS instance of arbitrary reticulation depth."""

    def __init__(self, network, alphabet):
        self.parents, _ = topology(network)
        self.root = network.root
        self.labels = tuple(network.labels)
        self.alphabet = tuple(sorted(set(alphabet)))
        if not self.alphabet or any(c is not None and c not in self.alphabet
                                    for c in network.labels):
            raise ValueError("the alphabet must be nonempty and contain each leaf state")
        graph = self.metric = Metric()
        self.member = {(v, s): graph.vertex()
                       for v in range(len(network.labels)) for s in self.alphabet}
        self.change = {(v, s): graph.vertex((0, 1, 0))
                       for v, s in self.member if v != self.root}

        def markers(v):
            return tuple(self.member[v, s] for s in self.alphabet)

        rows = [Row(markers(self.root), (ONE,))]
        for v, label in enumerate(network.labels):
            if label is not None:
                rows.extend((Row(markers(v), (ONE,)), Row((self.member[v, label],), (ONE,))))
            if v == self.root:
                continue
            parents = self.parents[v]
            capacity = tuple(i for u in parents for i in markers(u))
            rows.append(Row(markers(v), capacity, True))
            for s in self.alphabet:
                history = tuple(self.member[u, s] for u in parents)
                rows.append(Row((self.member[v, s],), (self.change[v, s],) + history, True))

        self.multiplier = len(self.change) + 1
        self.rows = {r: r.compile(graph, self.multiplier) for r in dict.fromkeys(rows)}
        self.blocks = sum((len(r.lhs) + len(r.rhs)) ** 2 for r in self.rows)
        self.shift = 8 * self.multiplier * self.blocks

    def complete(self, z):
        """Minimize each square for fixed membership and introduction bits."""
        for row, spare in self.rows.items():
            needed = -row.residual(z)
            for j, i in enumerate(spare):
                z[i] = int(j < needed)
        return self.metric.complete_paths(z)

    def extend(self, lineage):
        """Encode a feasible PPS lineage and choose attaining auxiliary colors."""
        z = [0] * len(self.metric.unary)
        for (v, s), i in self.member.items():
            z[i] = int(s in lineage[v])
        for (v, s), i in self.change.items():
            z[i] = int(s in lineage[v] and all(s not in lineage[u] for u in self.parents[v]))
        return self.complete(z)

    def decode(self, z):
        return {v: {s for s in self.alphabet if z[self.member[v, s]] == 1}
                for v in range(len(self.parents))}

    def safe_decode(self, z):
        """Return a feasible lineage with cost at most the coloring cost minus the shift."""
        if self.metric.value(z) <= self.shift + len(self.change):
            return self.decode(z)
        return {v: {self.alphabet[0] if s is None else s}
                for v, s in enumerate(self.labels)}
