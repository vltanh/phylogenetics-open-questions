"""Exact rooted edge-mu consensus with a fixed scaffold and hybrid exits."""
from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from fractions import Fraction


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


@dataclass
class Graph:
    root: int
    arcs: tuple[tuple[int, int], ...]
    labels: dict[int, int]

    def __post_init__(self):
        vertices = {self.root, *self.labels}
        for a, b in self.arcs:
            vertices.update((a, b))
        self.outgoing = {v: [] for v in vertices}
        self.indegree = dict.fromkeys(vertices, 0)
        for a, b in self.arcs:
            self.outgoing[a].append(b)
            self.indegree[b] += 1
        if (
            len(set(self.arcs)) != len(self.arcs)
            or set(self.labels) != {v for v in vertices if not self.outgoing[v]}
            or len(set(self.labels.values())) != len(self.labels)
            or {v for v in vertices if not self.indegree[v]} != {self.root}
        ):
            raise ValueError("Expected a single-root DAG with distinct leaf labels.")
        self.order = []
        queue = deque([self.root])
        pending = self.indegree.copy()
        while queue:
            v = queue.popleft()
            self.order.append(v)
            for u in self.outgoing[v]:
                pending[u] -= 1
                if pending[u] == 0:
                    queue.append(u)
        if len(self.order) != len(vertices):
            raise ValueError("The graph must be acyclic.")
        self.alphabet = tuple(sorted(self.labels.values()))
        self.coordinates = {label: i for i, label in enumerate(self.alphabet)}

    def leaf_vector(self, label):
        return tuple(int(j == self.coordinates[label]) for j in range(len(self.alphabet)))

    def representation(self):
        vectors = {}
        zero = (0,) * len(self.alphabet)
        for v in reversed(self.order):
            if v in self.labels:
                vectors[v] = self.leaf_vector(self.labels[v])
            else:
                vector = zero
                for u in self.outgoing[v]:
                    vector = add(vector, vectors[u])
                vectors[v] = vector
        counts = Counter(
            ("h" if self.indegree[v] > 1 else "t", vectors[v]) for _, v in self.arcs
        )
        counts["r", vectors[self.root]] += 1
        return counts


class Scaffold:
    def __init__(self, graph, hybrid_exits):
        if any(d > 1 for d in graph.indegree.values()):
            raise ValueError("The scaffold must be a rooted tree.")
        self.graph = graph
        self.hybrid_exits = dict(hybrid_exits)
        if graph.root in hybrid_exits or any(
            h not in graph.outgoing[b] or len(graph.outgoing[b]) < 2
            for b, h in hybrid_exits.items()
        ):
            raise ValueError("Each nonroot blob needs a hybrid exit and an ordinary exit.")

        self.entries = {}
        zero = (0,) * len(graph.alphabet)
        for v in reversed(graph.order):
            if v in graph.labels:
                self.entries[v] = graph.leaf_vector(graph.labels[v])
            else:
                vector = self.entries[self.hybrid_exits[v]] if v in self.hybrid_exits else zero
                for u in graph.outgoing[v]:
                    vector = add(vector, self.entries[u])
                self.entries[v] = vector
        self.background = Counter(("t", self.entries[v]) for _, v in graph.arcs)
        self.background["r", self.entries[graph.root]] += 1
        for h in self.hybrid_exits.values():
            self.background["h", self.entries[h]] += 2

    def expand(self, choices):
        graph = self.graph
        arcs = [(u, v) for u, v in graph.arcs if u not in self.hybrid_exits]
        next_vertex = max(graph.order) + 1
        for b, h in self.hybrid_exits.items():
            ordinary = set(graph.outgoing[b]) - {h}
            a, d = choices[b]
            if set(a) | set(d) != ordinary or len(a) + len(d) != len(ordinary):
                raise ValueError("Each ordinary exit must appear in exactly one list.")
            hybrid_vertex = next_vertex
            next_vertex += 1
            arcs.append((hybrid_vertex, h))
            for branch in (a, d):
                last = b
                for outlet in branch:
                    current = next_vertex
                    next_vertex += 1
                    arcs.append((last, current))
                    arcs.append((current, outlet))
                    last = current
                arcs.append((last, hybrid_vertex))
        return Graph(graph.root, tuple(arcs), graph.labels.copy())

    def optimize_blob(self, b, cost):
        h = self.hybrid_exits[b]
        leaves = [v for v in self.graph.outgoing[b] if v != h]
        count = 1 << len(leaves)
        v_h = self.entries[h]
        vectors = [v_h] * count
        best = [0] * count
        first = [-1] * count
        for mask in range(1, count):
            # Each subset gives the internal tree-edge vector at one position in a chain.
            lowbit = mask & -mask
            j = lowbit.bit_length() - 1
            vectors[mask] = add(vectors[mask ^ lowbit], self.entries[leaves[j]])
            increment = cost(("t", vectors[mask]))
            pending = mask
            choice = None
            while pending:
                bit = pending & -pending
                value = best[mask ^ bit]
                if choice is None or value < choice:
                    choice, first[mask] = value, bit
                pending ^= bit
            best[mask] = increment + choice
        all_mask = count - 1
        optimum = min(range(count), key=lambda mask: best[mask] + best[all_mask ^ mask])

        def decode(mask):
            branch = []
            while mask:
                bit = first[mask]
                branch.append(leaves[bit.bit_length() - 1])
                mask ^= bit
            return tuple(branch)

        complement = all_mask ^ optimum
        return (decode(optimum), decode(complement)), best[optimum] + best[complement]

    def median(self, profile):
        """Return optimal cycle lists and summed weighted rooted edge-mu distance."""
        total_weight = 0
        better_support = defaultdict(Fraction)
        background_loss = 0
        fixed_size = sum(self.background.values())
        for network, w in profile:
            if network.alphabet != self.graph.alphabet:
                raise ValueError("All input networks must use the same leaves.")
            weight = Fraction(w)
            if weight < 0:
                raise ValueError("Profile weights must be nonnegative.")
            total_weight += weight
            representation = network.representation()
            overlap = sum(
                min(mult, self.background[key]) for key, mult in representation.items()
            )
            background_loss += weight * (sum(representation.values()) + fixed_size - 2*overlap)
            for key, mult in representation.items():
                if mult > self.background[key]:
                    better_support[key] += weight
        if total_weight == 0:
            raise ValueError("Expected positive total weight.")

        cost = lambda key: total_weight - 2 * better_support.get(key, 0)
        choices = {}
        for b in self.hybrid_exits:
            choices[b], increment = self.optimize_blob(b, cost)
            background_loss += increment
        return choices, background_loss
