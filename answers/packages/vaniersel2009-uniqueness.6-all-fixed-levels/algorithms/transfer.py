"""Construct the triplet instance, synthesize a witness and recover an order on a raw DAG."""

from bisect import bisect_left
from collections import defaultdict, deque
from functools import lru_cache
from itertools import permutations, product
from math import isqrt


def trip(a, b, c):
    if len({a, b, c}) != 3:
        raise ValueError("triplet labels must differ")
    return min(a, b), max(a, b), c


def generator(k):
    if k < 1:
        raise ValueError("level must be positive")
    if k == 1:
        return [(0, 3), (0, 3)], [3], 1
    edges = [(0, 1), (0, 2)]
    for j in range(k - 1):
        for lane in (1, 2):
            edges.append((3*j + lane, 3*j + 3))
            successor = 3*j + 3 + lane if j + 2 < k else 3*k
            edges.append((3*j + lane, successor))
    return edges, list(range(3, 3*k + 1, 3)), 4*k - 5


class Network:
    """Arbitrary hashable vertices and an injective taxon-to-tip map."""

    def __init__(self, edges, leaves):
        self.edges = list(edges)
        self.leaves = dict(leaves)
        self.nodes = list(dict.fromkeys(t for e in self.edges for t in e))
        self.bit = {v: 1 << i for i, v in enumerate(self.nodes)}
        self.parents = {v: [] for v in self.nodes}
        self.children = {v: [] for v in self.nodes}
        if len(self.edges) != len(set(self.edges)):
            raise ValueError("parallel arcs")
        for a, b in self.edges:
            self.parents[b].append(a)
            self.children[a].append(b)
        roots = [v for v in self.nodes if not self.parents[v]]
        if len(roots) != 1:
            raise ValueError("expected a unique root")
        self.root = roots[0]
        incoming = {v: len(self.parents[v]) for v in self.nodes}
        todo = deque(roots)
        self.order = []
        while todo:
            u = todo.popleft()
            self.order.append(u)
            for v in self.children[u]:
                incoming[v] -= 1
                if not incoming[v]:
                    todo.append(v)
        if len(self.order) != len(self.nodes):
            raise ValueError("cycle")
        degrees = {v: (len(self.parents[v]), len(self.children[v])) for v in self.nodes}
        if any(d != (0, 2) if v == self.root else d not in {(1, 2), (1, 0), (2, 1)}
               for v, d in degrees.items()):
            raise ValueError("nonbinary vertex")
        tips = {v for v in self.nodes if not self.children[v]}
        if tips != set(self.leaves.values()) or len(tips) != len(self.leaves):
            raise ValueError("labels do not biject onto tips")

    def switchings(self):
        """Enumerate selected-parent ancestor sets for exact small-graph checks."""
        hybrid = [v for v in self.nodes if len(self.parents[v]) == 2]
        for bits in product((0, 1), repeat=len(hybrid)):
            choice = dict(zip(hybrid, bits))
            up = {self.root: self.bit[self.root]}
            for v in self.order[1:]:
                up[v] = self.bit[v] | up[self.parents[v][choice.get(v, 0)]]
            yield {i: up[v] for i, v in self.leaves.items()}

    def oracle(self):
        states = list(self.switchings())

        def displays(t):
            a, b, c = t
            return any(M[a] & M[b] & ~M[c] for M in states)
        return displays

    def markings(self):
        """A child is marked at p when its descendants meet an incomparable cone."""
        up, down = self.bit.copy(), self.bit.copy()
        for v in self.order:
            for p in self.parents[v]:
                up[v] |= up[p]
        for v in reversed(self.order):
            for c in self.children[v]:
                down[v] |= down[c]
        layers = defaultdict(list)
        for p in self.nodes:
            reach = up[p] | down[p]
            other = 0
            for r in self.nodes:
                if not (reach & self.bit[r]):
                    other |= down[r]
            marked = 0
            for c in self.children[p]:
                if down[c] & other:
                    marked |= down[c]
            if marked:
                layers[up[p].bit_count()].append(marked)
        return [layers[h] for h in sorted(layers)]

    def recover(self, labels):
        """Return predecessor counts with index tie breaks, exactly as in orderOf."""
        layers = self.markings()
        codes = []
        for a in labels:
            bit = self.bit[self.leaves[a]] if a is not None else 0
            codes.append(tuple(sum(1 << i for i, mask in enumerate(layer) if bit & mask)
                               for layer in layers))

        def before(c, d):
            for u, v in zip(c, d):
                if u != v:
                    return not (u & ~v)
            return False
        n = len(labels)
        return [sum(before(c, d) for c in codes)*(n + 1) + i for i, d in enumerate(codes)]


def network(k, regions):
    """Each side carries ordered exits. A list at an exit specifies its pendant tree."""
    arcs, sinks, _ = generator(k)
    edges, leaves = [], {}

    def attach(u, group):
        if not group:
            raise ValueError("empty exit")
        for a in group[:-1]:
            fork, tip = ("fork", len(edges)), ("leaf", a)
            edges.extend([(u, fork), (fork, tip)])
            leaves[a] = tip
            u = fork
        a = group[-1]
        leaves[a] = ("leaf", a)
        edges.append((u, leaves[a]))

    for i, (u, v) in enumerate(arcs):
        for j, group in enumerate(regions.get(i, [])):
            port = ("port", i, j)
            edges.append((u, port))
            attach(port, group)
            u = port
        edges.append((u, v))
    for i, sink in enumerate(sinks, len(arcs)):
        attach(sink, [a for group in regions[i] for a in group])
    return Network(edges, leaves)


@lru_cache(None)
def frame(k):
    arcs, sinks, rail = generator(k)
    slots = ([0] if k == 1 else []) + list(range(len(arcs) + len(sinks)))
    z, x = slots.index(rail), len(slots) - 1
    regions = defaultdict(list)
    for i, s in enumerate(slots):
        regions[s].append([i])
    has = network(k, regions).oracle()
    Q = frozenset((a, b, c) for a, b, c in permutations(range(len(slots)), 3)
                  if a < b and has((a, b, c)))
    return tuple(slots), x, z, Q


def links(m):
    length = isqrt(m - 1) + 1
    result = []
    for i in range(length**2):
        a, b = divmod(i, length)
        for p, q in ((a+2*b, b), (a+2*b+1, b), (a, b+2*a), (a, b+2*a+1)):
            j = (p % length)*length + q % length
            if i != j:
                result.append((i, j))
    return result


def private(g, s):
    pair = s*s + g if g < s else g*g + g + s
    return 3*pair + 2


class Instance:
    """Arc order determines the private labels. The default packet uses no links."""

    def __init__(self, k, arcs, mode="direct"):
        self.k = k
        self.arcs = list(arcs)
        if not self.arcs or len(set(self.arcs)) != len(self.arcs):
            raise ValueError("expected a nonempty list of distinct arcs")
        if any(min(u, v) < 0 or u == v for u, v in self.arcs):
            raise ValueError("negative vertex or loop")
        if mode not in {"direct", "shared", "linked"}:
            raise ValueError("unknown mode")
        self.slots, x, z, Q = frame(k)
        m = len(self.arcs)
        self.local = []
        self.extra = []
        self.links = links(m) if mode == "linked" else []
        self.data = []
        self.owner = {}

        def package(g, pairs):
            guard = set()
            for a, b in pairs:
                name = [a if i == x else b if i == z else private(g, i)
                        for i in range(len(self.slots))]
                for i, t in enumerate(name):
                    if self.owner.setdefault(t, i) != i:
                        raise ValueError("inconsistent assignment")
                guard.update(trip(name[i], name[j], name[l]) for i, j, l in Q)
            return guard

        for i, (u, v) in enumerate(self.arcs):
            a = 1 if mode == "shared" else 6*i + 1
            pairs = [(a, 3*u), (a, 3*v)]
            if mode != "direct":
                pairs.append((a, a+3))
            self.local.append(package(i, pairs))
            self.data.append(trip(a, 3*v, 3*u))
        for j, (a, b) in enumerate(self.links):
            first, last = 6*a + 1, 6*b + 1
            for copy in range(5):
                self.extra.append(package(m + 5*j + copy, [(first, first+3), (first, last+3),
                                                            (last, last+3)]))
        self.guards = set().union(*self.local, *self.extra)
        self.observations = self.guards.union(self.data)
        self.labels = {a: i for i, a in enumerate(sorted(self.owner))}
        self.dense = {trip(self.labels[a], self.labels[b], self.labels[c])
                      for a, b, c in self.observations}

    def synthesize(self, ranks):
        groups = [[] for _ in self.slots]
        for a, i in self.owner.items():
            groups[i].append(a)
        z = frame(self.k)[2]
        regions = defaultdict(list)
        for i, side in enumerate(self.slots):
            if i == z:
                order = sorted(groups[i], key=lambda t: (-1 if t % 3 else ranks[t//3], t))
                regions[side].extend([[self.labels[t]] for t in order])
            else:
                regions[side].append([self.labels[t] for t in groups[i]])
        return network(self.k, regions)

    def recover(self, graph):
        n = max(max(e) for e in self.arcs) + 1
        names = sorted(self.labels)
        indices = [bisect_left(names, 3*i) for i in range(n)]
        return graph.recover([i if i < len(names) else None for i in indices])

    def forward(self, ranks):
        return sum(ranks[u] < ranks[v] for u, v in self.arcs)


def fallback_order(n, arcs):
    """Give an oriented subcubic digraph an order with at least 2m/3 forward arcs."""
    incoming, outgoing = [set() for _ in range(n)], [set() for _ in range(n)]
    for u, v in arcs:
        if not (0 <= u < n and 0 <= v < n) or u == v or v in outgoing[u] | incoming[u]:
            raise ValueError("expected a simple orientation")
        outgoing[u].add(v)
        incoming[v].add(u)
    active = set(range(n))
    prefix, suffix = [], []

    def degree(v):
        return len(incoming[v]) + len(outgoing[v])

    def remove(v):
        for u in incoming[v]:
            outgoing[u].remove(v)
        for u in outgoing[v]:
            incoming[u].remove(v)
        active.remove(v)

    if any(degree(v) > 3 for v in active):
        raise ValueError("expected maximum total degree three")
    for v in range(n):
        if degree(v) == 3:
            (prefix if len(outgoing[v]) >= 2 else suffix).append(v)
            remove(v)
    while active:
        sources = [v for v in active if not incoming[v]]
        # With no source, all remaining components are directed cycles.
        v = min(sources or active)
        prefix.append(v)
        remove(v)
    ranks = [0]*n
    for i, v in enumerate(prefix + suffix[::-1]):
        ranks[v] = i
    return ranks


def subcubic(n, edges):
    """Subcubic vertex cover to total-degree-three forward arcs."""
    neighbors = [set() for _ in range(n)]
    for u, v in edges:
        if not 0 <= u < v < n or v in neighbors[u]:
            raise ValueError("expected distinct ordered endpoint pairs u < v")
        neighbors[u].add(v)
        neighbors[v].add(u)
    if not n or any(not 1 <= len(s) <= 3 for s in neighbors):
        raise ValueError("expected positive degrees at most three")
    ports = [{u: i for i, u in enumerate(sorted(s))} for s in neighbors]
    chain = [(6*v+i, 6*v+i+1) for v in range(n) for i in range(5)]
    cross = [(6*v+5-i, 6*u+ports[u][v]) for v, row in enumerate(ports) for u, i in row.items()]
    return chain + cross


def encode(n, cover):
    def tier(i):
        v, j = divmod(i, 6)
        if v in cover:
            return 3 if j < 3 else 0
        return 1 if j < 3 else 2
    return [tier(i)*6*n + i for i in range(6*n)]


def decode(arcs, ranks):
    return {i//6 for i, j in arcs if ranks[i] >= ranks[j]}


if __name__ == "__main__":
    import argparse
    import json

    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("level", type=int)
    args.add_argument("arcs", type=json.loads, help="JSON array of distinct ordered pairs")
    args.add_argument("--mode", default="direct", choices=("direct", "shared", "linked"))
    args.add_argument("--ranks", type=json.loads, help="priority per vertex, starting at vertex 0")
    options = args.parse_args()
    T = Instance(options.level, map(tuple, options.arcs), options.mode)
    n = max(max(e) for e in T.arcs) + 1
    order = list(range(n)) if options.ranks is None else options.ranks
    if len(order) != n or len(set(order)) != n:
        args.error("supply a distinct priority for each vertex")
    N = T.synthesize(order)
    witness = N.oracle()
    ranks = T.recover(N)
    print(json.dumps(dict(guards=len(T.guards), labels=len(N.leaves), forward=T.forward(order),
                          displayed=sum(map(witness, T.dense)), recovered=ranks,
                          recovered_forward=T.forward(ranks)), indent=2))
