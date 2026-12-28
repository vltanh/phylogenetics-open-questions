"""Topologically ordered networks, bridge components, blocks and witnesses."""

from collections import deque
from dataclasses import dataclass
from itertools import product


def bridges(adj):
    """Low-link DFS on a connected simple graph, with explicit stack frames."""
    seen = [-1] * len(adj)
    low = seen.copy()
    parent = seen.copy()
    cut = set()
    low[0] = seen[0] = 0
    stack = [(0, iter(adj[0]))]
    stamp = 1
    while stack:
        u, edges = stack[-1]
        v = next(edges, None)
        if v is None:
            stack.pop()
            a = parent[u]
            if a != -1:
                if low[u] > seen[a]:
                    cut.add((min(a, u), max(a, u)))
                low[a] = min(low[a], low[u])
        elif seen[v] == -1:
            low[v] = seen[v] = stamp
            stamp += 1
            parent[v] = u
            stack.append((v, iter(adj[v])))
        elif v != parent[u]:
            low[u] = min(low[u], seen[v])
    assert stamp == len(adj)
    return cut


class Network:
    """Parents precede the child. Vertex zero is the root."""

    def __init__(self, parents):
        self.pa = tuple(tuple(ps) for ps in parents)
        self.V = range(len(self.pa))
        assert self.pa and not self.pa[0]
        self.ch = [[] for _ in self.V]
        for v in self.V[1:]:
            ps = self.pa[v]
            assert 1 <= len(ps) == len(set(ps)) <= 2
            for a in ps:
                assert 0 <= a < v
                self.ch[a].append(v)
        self.tips = frozenset(v for v in self.V if not self.ch[v])
        self.adj = [self.pa[v] + tuple(self.ch[v]) for v in self.V]
        cut = bridges(self.adj)
        self.tag = {}
        self.parts = {}
        for b in self.V:
            if b in self.tag:
                continue
            assert not self.pa[b] or (len(self.pa[b]) == 1 and (self.pa[b][0], b) in cut)
            self.parts[b] = []
            self.tag[b] = b
            todo = [b]
            while todo:
                v = todo.pop()
                for u in self.adj[v]:
                    if u not in self.tag and (min(u, v), max(u, v)) not in cut:
                        self.tag[u] = b
                        todo.append(u)
        self.exits = {b: [] for b in self.parts}
        for v in self.V:
            b = self.tag[v]
            self.parts[b].append(v)
            if v == b and v:
                self.exits[self.tag[self.pa[b][0]]].append(v)
            elif v != b:
                assert all(self.tag[u] == b for u in self.pa[v])
        self.level = max(sum(len(self.pa[v]) == 2 for v in vs)
                         for vs in self.parts.values())
        self.depth = [-1] * len(self.V)
        self.depth[0] = 0
        todo = deque([0])
        while todo:
            v = todo.popleft()
            for u in self.adj[v]:
                if self.depth[u] == -1:
                    self.depth[u] = self.depth[v] + 1
                    todo.append(u)

    def binary(self):
        for v in self.V:
            if len(self.pa[v]) == 2:
                assert len(self.ch[v]) == 1
            elif v not in self.tips:
                assert len(self.ch[v]) == 2 or (v == 0 and len(self.ch[v]) == 1)

    def check_forced(self, forced):
        for v, bit in forced.items():
            assert v in self.V and len(self.pa[v]) == 2 and bit in (0, 1)

    def parent(self, v, bit):
        return self.pa[v][bit] if v else None

    def choices(self, vs, forced):
        """One bit per reticulation. No Cartesian factor for ordinary vertices."""
        bits = [v for v in vs if len(self.pa[v]) == 2]
        choices = [(forced[v],) if v in forced else (0, 1) for v in bits]
        for code in product(*choices):
            yield dict(zip(bits, code))


@dataclass(frozen=True)
class Block:
    p: int
    columns: tuple
    weights: tuple

    def check(self, net):
        assert self.p > 0 and len(self.columns) == len(self.weights)
        for col, w in zip(self.columns, self.weights):
            assert isinstance(w, int) and w >= 0 and len(col) == len(net.V)
            assert all(0 < mask < 1 << self.p for mask in col)

    def project(self, vertices):
        return Block(self.p, tuple(tuple(col[v] for v in vertices)
                                   for col in self.columns), self.weights)

    def take(self, indices):
        indices = tuple(indices)
        return Block(self.p, tuple(self.columns[i] for i in indices),
                     tuple(self.weights[i] for i in indices))

    def distance(self, x, y):
        assert len(x) == len(y) == len(self.weights)
        return sum(w for a, b, w in zip(x, y, self.weights) if a != b)


def alignment(net, p, rows, weights=None):
    """Rows on taxa. A cell is a symbol index, an iterable of indices, or None."""
    assert set(rows) == net.tips and p > 0
    width = len(next(iter(rows.values())))
    assert all(len(row) == width for row in rows.values())
    full = (1 << p) - 1
    columns = [[full] * len(net.V) for _ in range(width)]
    for v, row in rows.items():
        for i, cell in enumerate(row):
            if cell is not None:
                symbols = {cell} if isinstance(cell, int) else set(cell)
                assert symbols and all(0 <= a < p for a in symbols)
                columns[i][v] = sum(1 << a for a in symbols)
    data = Block(p, tuple(map(tuple, columns)),
                 (1,) * width if weights is None else tuple(weights))
    data.check(net)
    return data


@dataclass(frozen=True)
class Result:
    cost: int
    bits: tuple
    words: tuple

    def check(self, net, data, forced=None):
        assert len(self.bits) == len(self.words) == len(net.V)
        assert all(self.bits[v] == b for v, b in (forced or {}).items())
        total = 0
        for v, bit in enumerate(self.bits):
            assert 0 <= bit < max(1, len(net.pa[v]))
            x = self.words[v]
            assert len(x) == len(data.weights)
            for a, col in zip(x, data.columns):
                assert 0 <= a < data.p and col[v] >> a & 1
            if v:
                total += data.distance(x, self.words[net.parent(v, bit)])
        assert total == self.cost, (total, self.cost)
        return self


def normalize(net):
    """Bypass all regions with one outgoing bridge. Return a witness lift."""
    net.binary()
    keep = [v for v in net.V if len(net.exits[net.tag[v]]) != 1]
    index = {v: i for i, v in enumerate(keep)}
    up = {}
    for b, nodes in net.parts.items():
        if b in index:
            continue
        a = net.parent(b, 0)
        source = up.get(a, a)
        for v in nodes:
            up[v] = source
    pa = []
    for v in keep:
        ps = [up.get(a, a) for a in net.pa[v]]
        pa.append(tuple(index[a] for a in ps if a is not None))
    small = Network(pa)
    small.binary()
    assert small.level <= net.level
    assert all(len(children) >= 2 or b in small.tips for b, children in small.exits.items())

    def lift(out):
        bits = [0] * len(net.V)
        words = [None] * len(net.V)
        for v, i in index.items():
            bits[v], words[v] = out.bits[i], out.words[i]
        for v, a in up.items():
            words[v] = out.words[0] if a is None else words[a]
        return Result(out.cost, tuple(bits), tuple(words))

    return small, keep, lift
