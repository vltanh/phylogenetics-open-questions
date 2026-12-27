"""Reference implementation of fixed-library DIALIGN repair with protected fragments."""

from collections import defaultdict, deque
from dataclasses import dataclass
from itertools import combinations


@dataclass(frozen=True)
class Fragment:
    """A pair of nonempty segments in distinct zero-based input sequences."""

    first: tuple[int, int]
    second: tuple[int, int]
    length: int
    weight: int

    def matches(self):
        (i, x), (j, y) = self.first, self.second
        return [((i, x + offset), (j, y + offset)) for offset in range(self.length)]


def search(graph, source):
    """A breadth-first search retains the specific arc token used to reach each vertex."""
    parents = {source: (None, None)}
    queue = deque([source])
    while queue:
        u = queue.popleft()
        for v, token in graph[u]:
            if v not in parents:
                parents[v] = u, token
                queue.append(v)
    return parents


def components(graph):
    reverse = {x: [] for x in graph}
    for u, outgoing in graph.items():
        for v, _ in outgoing:
            reverse[v].append(u)

    finish, seen = [], set()
    for root in graph:
        todo = [(root, False)]
        while todo:
            u, exiting = todo.pop()
            if exiting:
                finish.append(u)
            elif u not in seen:
                seen.add(u)
                todo.append((u, True))
                todo.extend((v, False) for v, _ in graph[u] if v not in seen)

    part = {}
    for root in reversed(finish):
        if root in part:
            continue
        todo = [root]
        while todo:
            u = todo.pop()
            if u not in part:
                part[u] = root
                todo.extend(v for v in reverse[u] if v not in part)
    return part


class Problem:
    def __init__(self, sequences, fragments):
        self.sequences = tuple(sequences)
        self.fragments = tuple(fragments)
        self.vertices = tuple(
            (i, p) for i, seq in enumerate(self.sequences) for p in range(len(seq))
        )
        self.thread = {u: (u[0], u[1] + 1) for u in self.vertices
                       if u[1] + 1 < len(self.sequences[u[0]])}
        for f in self.fragments:
            if f.length < 1 or f.weight < 0 or f.first[0] == f.second[0]:
                raise ValueError("Fragments need two distinct input threads, positive length and nonnegative weight")
            for sequence, begin in (f.first, f.second):
                if (not 0 <= sequence < len(self.sequences) or begin < 0 or
                        begin + f.length > len(self.sequences[sequence])):
                    raise ValueError("Fragment extends beyond an input thread")

    def weight(self, ids):
        return sum(self.fragments[i].weight for i in ids)

    def graph(self, active, include_threads=True):
        graph = {u: [] for u in self.vertices}
        if include_threads:
            for u, v in self.thread.items():
                graph[u].append((v, None))
        for i in active:
            for u, v in self.fragments[i].matches():
                graph[u].append((v, i))
                graph[v].append((u, i))
        return graph

    def conflict(self, active):
        """Return the support IDs of a strict closed walk, or None if consistent."""
        graph = self.graph(active)
        part = components(graph)
        for u, v in self.thread.items():
            if part[u] == part[v]:
                labels = set()
                parents = search(graph, v)
                while u != v:
                    u, token = parents[u]
                    if token is not None:
                        labels.add(token)
                return labels
        return None

    def bounded_repair(self, active, protected, proposal, cap):
        """Return a minimum-weight release set with at most cap fragment IDs."""
        removable = active - protected
        if cap < 0:
            raise ValueError("Release cap must be nonnegative")

        def visit(released):
            witness = self.conflict((active - released) | proposal)
            if witness is None:
                return released
            if len(released) == cap:
                return None
            branches = (
                visit(released | {f}) for f in witness & removable
            )
            return min((r for r in branches if r is not None),
                       key=self.weight, default=None)

        return visit(frozenset())

    def unit_repair(self, active, protected, proposal):
        """Return a minimum-weight repair for a single new match with unit releases."""
        if len(proposal) != 1:
            raise ValueError("The minimum-cut rule needs one proposed fragment")
        new = self.fragments[next(iter(proposal))]
        removable = active - protected
        if new.length != 1 or any(self.fragments[i].length != 1 for i in removable):
            raise ValueError("The minimum-cut rule needs unit fragments for admission and release")
        if self.conflict(active | proposal) is None:
            return frozenset()

        source, sink = new.matches()[0]
        graph = self.graph(active)
        if sink not in search(graph, source):
            source, sink = sink, source
        high = 1 + self.weight(removable)
        residual = {u: defaultdict(int) for u in self.vertices}
        for u, outgoing in graph.items():
            for v, f in outgoing:
                capacity = self.fragments[f].weight if f in removable else high
                residual[u][v] += capacity
                # Include a residual arc even when the original graph had no reverse arc.
                residual[v].setdefault(u, 0)

        flow = 0
        while flow < high:
            positive = {
                u: [(v, None) for v, cap in row.items() if cap > 0]
                for u, row in residual.items()
            }
            reachable = search(positive, source)
            if sink not in reachable:
                return frozenset(
                    i for i in removable
                    if sum(u in reachable for u in self.fragments[i].matches()[0]) == 1
                )
            path = []
            v = sink
            while v != source:
                u, _ = reachable[v]
                path.append((u, v))
                v = u
            pushed = min(residual[u][v] for u, v in path)
            for u, v in path:
                residual[u][v] -= pushed
                residual[v][u] += pushed
            flow += pushed

        return None

    def marked_alignment(self, active):
        """Give literal letter nodes with occurrence labels, rings and threaded arcs."""
        if self.conflict(active) is not None:
            raise ValueError("A marked alignment needs a consistent set of fragments")
        columns = components(self.graph(active, include_threads=False))
        nodes, rings, arcs = defaultdict(list), defaultdict(set), defaultdict(list)
        for occ, column in columns.items():
            i, p = occ
            nodes[column, self.sequences[i][p]].append(occ)
            rings[column].add(self.sequences[i][p])
        threads = tuple(
            [(columns[i, p], letter) for p, letter in enumerate(sequence)]
            for i, sequence in enumerate(self.sequences)
        )
        for u, v in self.thread.items():
            i, p = u
            arcs[threads[i][p], threads[i][p + 1]].append((u, v))
        return {
            "nodes": dict(nodes), "rings": dict(rings), "arcs": dict(arcs),
            "threads": threads,
            "direct_support": {i: self.fragments[i].matches() for i in sorted(active)},
        }

    def improve(self, active, protected, max_packet, max_releases):
        """Yield the input and successive improved states, ending at the bounded local optimum."""
        active, protected = frozenset(active), frozenset(protected)
        if max_packet < 1 or max_releases < 0 or not protected <= active:
            raise ValueError("Packet limits and protected IDs must be valid")
        if self.conflict(active) is not None:
            raise ValueError("The initial state must be consistent")
        library = frozenset(range(len(self.fragments)))
        yield active
        while True:
            remaining = sorted(library - active)
            for packet in (
                frozenset(p)
                for size in range(1, min(max_packet, len(remaining)) + 1)
                for p in combinations(remaining, size)
            ):
                released = self.bounded_repair(active, protected, packet, max_releases)
                if released is not None and self.weight(released) < self.weight(packet):
                    active = (active - released) | packet
                    yield active
                    break
            else:
                return
