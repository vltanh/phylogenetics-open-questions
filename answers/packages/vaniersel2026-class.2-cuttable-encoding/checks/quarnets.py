"""Independent graph checks for bridge trimming, fork reductions and marked kernels."""

from collections import Counter
from itertools import combinations, permutations, product


class Graph:
    def __init__(self):
        self.adj = {}
        self.leaves = {}
        self.serial = 0

    def new(self):
        v = self.serial
        self.serial += 1
        self.adj[v] = set()
        return v

    def join(self, x, y):
        assert x != y
        self.adj[x].add(y)
        self.adj[y].add(x)

    def split(self, x, y):
        self.adj[x].remove(y)
        self.adj[y].remove(x)

    def remove(self, x):
        for y in self.adj[x].copy():
            self.split(x, y)
        del self.adj[x]

    def mark(self, x, label):
        assert label not in self.leaves
        y = self.new()
        self.leaves[label] = y
        self.join(x, y)

    def edges(self):
        return {(x, y) for x, nbrs in self.adj.items() for y in nbrs if x < y}

    def copy(self):
        other = Graph()
        other.adj = {v: ns.copy() for v, ns in self.adj.items()}
        other.leaves = self.leaves.copy()
        other.serial = self.serial
        return other

    def reach(self, start, blocked=()):
        seen = {start}
        order = [start]
        for v in order:
            for u in self.adj[v]:
                if u not in seen and u not in blocked:
                    seen.add(u)
                    order.append(u)
        return seen

    def bridges(self):
        for x, y in self.edges():
            self.split(x, y)
            block = self.reach(x)
            self.join(x, y)
            if y not in block:
                yield block, self.adj.keys() - block

    def trim(self):
        active = set(self.leaves.values())
        unused = set()
        for pair in self.bridges():
            for block in pair:
                if block.isdisjoint(active):
                    unused.update(block)
        for x in unused:
            self.remove(x)

    def squeeze(self, reverse=False):
        while True:
            p = next((x for x in sorted(self.adj, reverse=reverse) if len(self.adj[x]) == 2), None)
            if p is None:
                return
            a, b = self.adj[p]
            self.remove(p)
            self.join(a, b)

    def restrict(self, labels, reverse=False):
        g = self.copy()
        g.leaves = {x: v for x, v in self.leaves.items() if x in labels}
        g.trim()
        g.squeeze(reverse)
        g.binary()
        return g

    def binary(self):
        leaves = set(self.leaves.values())
        assert self.reach(next(iter(leaves))) == set(self.adj)
        assert all(len(ns) == (1 if x in leaves else 3) for x, ns in self.adj.items())
        for p, q in self.bridges():
            assert not p.isdisjoint(leaves) and not q.isdisjoint(leaves)

    def displays(self, a, b, c, d):
        x, y, v, w = [self.leaves[t] for t in (a, b, c, d)]

        def visit(u, seen):
            if u == y:
                return w in self.reach(v, seen)
            return any(visit(s, seen | {s}) for s in self.adj[u] - seen - {v, w})

        return visit(x, {x})


def isomorphic(g, h):
    if g.leaves.keys() != h.leaves.keys() or len(g.adj) != len(h.adj):
        return False
    colors = []
    for graph in (g, h):
        marks = {v: x for x, v in graph.leaves.items()}
        colors.append({u: (1, marks[u]) if u in marks else (0, 0) for u in graph.adj})
    while True:
        ids = {}
        new = [{v: ids.setdefault((old[v], tuple(sorted(old[w] for w in nbrs))), len(ids))
                for v, nbrs in graph.adj.items()} for old, graph in zip(colors, (g, h))]
        if Counter(new[0].values()) != Counter(new[1].values()):
            return False
        done = len(set(colors[0].values())) == len(ids)
        colors = new
        if done:
            break
    possible = {v: {u for u, c in colors[1].items() if c == colors[0][v]} for v in g.adj}
    mapping = {}
    used = set()

    def search():
        if len(mapping) == len(possible):
            return True
        x = min((v for v in possible if v not in mapping),
                key=lambda v: (len(possible[v] - used), -len(g.adj[v] & mapping.keys())))
        for y in possible[x] - used:
            if any((i in g.adj[x]) != (j in h.adj[y]) for i, j in mapping.items()):
                continue
            mapping[x] = y
            used.add(y)
            if search():
                return True
            used.remove(y)
            del mapping[x]
        return False

    return search()


def expand(g, word, left, right):
    for a in word:
        if isinstance(a, int):
            port = g.new()
            g.join(left, port)
            g.mark(port, a)
            left = port
        else:
            u, v = g.new(), g.new()
            g.join(left, u)
            for arm in a:
                expand(g, arm, u, v)
            left = v
    g.join(left, right)


def restrict_word(word, keep):
    result = []
    for atom in word:
        if isinstance(atom, int):
            if atom in keep:
                result.append(atom)
        else:
            arms = tuple(restrict_word(branch, keep) for branch in atom)
            if any(arms):
                result.append(arms)
    return tuple(result)


def addresses(word, prefix=()):
    for i, atom in enumerate(word):
        if isinstance(atom, int):
            yield atom, prefix + ((i, None),)
        else:
            for b, arm in enumerate(atom):
                yield from addresses(arm, prefix + ((i, b),))


def trace(pos, a, b):
    share = 0
    sign = None
    for (i, u), (j, v) in zip(pos[a], pos[b]):
        if i != j:
            sign = i < j
            break
        if u != v or u is None:
            break
        share += 1
    return len(pos[a])-1, len(pos[b])-1, share, sign


def expand_from_trace(g, positions, left, right):
    # Reconstruct only from the table of pair information.
    labels = list(positions)
    obs = {(x, y): trace(positions, x, y) for x, y in product(labels, repeat=2)}
    depth = {x: obs[x, x][0] for x in labels}
    poles = {}

    def socket(x, d, bit):
        if depth[x] == d:
            key = (x,)
        else:
            members = frozenset(y for y in labels if obs[x, y][2] > d or
                                (obs[x, y][2] == d and obs[x, y][3] is None))
            key = (members, d, bit)
        if key not in poles:
            poles[key] = g.new()
            if depth[x] == d:
                g.mark(poles[key], x)
        return poles[key]

    def next_to(x, y, d, side):
        return obs[x, y][2:] == (d, side)

    for x in labels:
        for d in range(depth[x] + 1):
            for bit in (False, True):
                u = socket(x, d, bit)
                farther = [y for y in labels if next_to(x, y, d, bit)]
                if not farther:
                    g.join(u, socket(x, d-1, bit) if d else (right if bit else left))
                for y in farther:
                    if not any(next_to(z, y, d, bit) for z in farther):
                        g.join(u, socket(y, d, not bit))
                if d < depth[x] and not any(obs[x, y][2:] == (d, None) for y in labels):
                    g.join(u, socket(x, d, not bit))


def ring(word, use_table=False):
    g = Graph()
    root = g.new()
    g.mark(root, 0)
    if use_table:
        expand_from_trace(g, dict(addresses(word)), root, root)
    else:
        expand(g, word, root, root)
    g.squeeze()
    return g


def kernel(words, use_table=False, uniform=False):
    g = Graph()
    for _ in range(4):
        g.new()
    for (x, y), word in zip(combinations(range(4), 2), words):
        if uniform and not word:
            z = g.new()
            g.join(x, z)
            g.join(z, y)
        elif use_table and word:
            expand_from_trace(g, dict(addresses(word)), x, y)
        else:
            expand(g, word, x, y)
    return g


def check_words():
    left = (((1, 2), (3, 4)),)
    right = ((((5,), ()), 6), (7, 8))
    outer = ((left, (right,)),)
    nested = (((3, 4), (5,)), 6)
    forms = [(1, 2, 3, 4), (1, ((2,), ()), 3, 4), outer, (((1, 2), nested), 7, 8)]
    disjoint = 0
    for word in forms:
        source = ring(word)
        source.binary()
        assert isomorphic(source, ring(word, True))
        pos = dict(addresses(word))
        for n in (1, 2, 3):
            for labels in combinations(pos, n):
                smaller = restrict_word(word, labels)
                masked = dict(addresses(smaller))
                expected = ring(smaller)
                actual = source.restrict((0,) + labels)
                assert isomorphic(expected, actual)
                assert isomorphic(expected, ring(smaller, True))
                for x, y in product(labels, repeat=2):
                    assert trace(pos, x, y) == trace(masked, x, y)
        for a, b, c, d in permutations(pos, 4):
            ab, cd = trace(pos, a, b)[3], trace(pos, c, d)[3]
            if ab is None or cd is None:
                continue
            if any(trace(pos, x, y)[3] is not None for x, y in product([a, b], [c, d])):
                continue
            disjoint += 1
            assert source.displays(a, c, b, d) == (ab == cd)
            assert source.displays(a, d, b, c) == (ab != cd)
    assert disjoint
    words = ((), (12,), forms[2], (), (9, 10), (11,))
    g = kernel(words)
    g.binary()
    assert isomorphic(g, kernel(words, True))
    smooth = kernel(words, True, uniform=True)
    mids = {x for x, ns in smooth.adj.items() if len(ns) == 2}
    assert mids and all(smooth.adj[x].isdisjoint(mids) for x in mids)
    smooth.squeeze()
    assert isomorphic(g, smooth)
    for labels in combinations(g.leaves, 4):
        reduced = [restrict_word(w, labels) for w in words]
        expected = kernel(reduced)
        uniform = kernel(reduced, True, uniform=True)
        uniform.squeeze(reverse=True)
        assert isomorphic(uniform, expected)
        actual = g.restrict(labels)
        assert isomorphic(expected, actual)
        assert isomorphic(expected, g.restrict(labels, reverse=True))


def diamond(g, x, y):
    p, q, a, b = [g.new() for _ in range(4)]
    for u, v in [(x, p), (p, a), (p, b), (a, b), (q, a), (q, b), (q, y)]:
        g.join(u, v)


def profile(g):
    result = Counter()
    marks = set(g.leaves.values())
    reverse = {v: x for x, v in g.leaves.items()}
    for l, r in g.bridges():
        split = tuple(sorted(tuple(sorted(reverse[x] for x in side & marks)) for side in (l, r)))
        result[split] += 1
    return result


def check_bridges():
    g = Graph()
    left, right, middle = g.new(), g.new(), g.new()
    diamond(g, left, middle)
    diamond(g, middle, right)
    g.mark(middle, 4)
    g.mark(left, 0)
    g.mark(left, 1)
    g.mark(right, 2)
    g.mark(right, 3)
    g.binary()
    p = profile(g.restrict([0, 1, 2, 3]))
    assert p[((0, 1), (2, 3))] == 3
    assert profile(g.restrict([0, 1, 2, 4]))[((0, 1), (2, 4))] == 2
    for labels in combinations(g.leaves, 4):
        deck = g.restrict(labels)
        for triple in combinations(labels, 3):
            assert isomorphic(deck.restrict(triple), g.restrict(triple))
    h = Graph()
    a, b, c = h.new(), h.new(), h.new()
    h.join(a, b)
    h.join(b, c)
    h.join(a, c)
    p, q = h.new(), h.new()
    h.join(p, a)
    h.join(q, b)
    h.mark(p, 0)
    h.mark(p, 1)
    h.mark(q, 2)
    h.mark(q, 3)
    h.mark(c, 4)
    h.binary()
    collapsed = h.restrict([0, 1, 2, 3])
    assert profile(collapsed)[((0, 1), (2, 3))] == 1


def run():
    check_words()
    check_bridges()
    print("PASS restriction, order, nested fork and bridge checks")


if __name__ == "__main__":
    run()
