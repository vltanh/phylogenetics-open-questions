"""Uniform quartet queries via two-edge cuts and cubic torsos.

The reference routines find cuts by repeated bridge searches. The paper
describes the linear-time substitutions for building the same data.
"""

from collections import Counter, defaultdict

from cubic import Cubic, noncrossing
from navigation import TreeIndex
from oracle import PAIRINGS, QuartetOracle, adjacency, bridges, main


def cactus(n, edges):
    """Refine classes by bridge components after each single deletion."""
    labels = [0] * n
    cycles = set()
    g = adjacency(n, edges)
    for a, b in edges:
        g[a].remove(b)
        g[b].remove(a)
        cut = bridges(g)
        if cut:
            cycles.add(frozenset(cut | {(a, b)}))
            cc = [-1] * n
            for start in range(n):
                if cc[start] != -1:
                    continue
                todo = [start]
                cc[start] = start
                for u in todo:
                    for v in g[u]:
                        if cc[v] == -1 and tuple(sorted((u, v))) not in cut:
                            todo.append(v)
                            cc[v] = start
            new = {}
            labels = [new.setdefault(pair, len(new)) for pair in zip(labels, cc)]
        g[a].add(b)
        g[b].add(a)
    return labels, cycles


def tour(cycle, labels):
    """Give the incoming and outgoing endpoint of each visited class."""
    incident = defaultdict(list)
    for x, y in cycle:
        incident[labels[x]].append((x, y))
        incident[labels[y]].append((y, x))
    first, other = next(iter(cycle))
    x, prev = other, first
    for _ in range(len(cycle)):
        (step,) = (e for e in incident[labels[x]] if e != (x, prev))
        y, dest = step
        yield labels[x], x, y
        x, prev = dest, y
    if (x, prev) != (other, first):
        raise AssertionError("The quotient cycle does not close")


class Polygon:
    @staticmethod
    def check(marks):
        return noncrossing(marks)


def make_tree(n, edges):
    labels, cycles = cactus(n, edges)
    classes = Counter(labels)
    blocks = {k: [] for k in classes if classes[k] > 1}
    for x, y in edges:
        k = labels[x]
        if k == labels[y]:
            blocks[k].append((x, y))
    tree = []
    parts = []
    leaves = {}

    def new(piece):
        tree.append({})
        parts.append(piece)
        return len(tree) - 1

    node = {k: new(None) for k in blocks}
    for cycle in cycles:
        z = new(Polygon())
        for slot, (k, x, y) in enumerate(tour(cycle, labels)):
            if k in blocks:
                u = node[k]
                edge = len(blocks[k])
                blocks[k].append((x, y))
                tree[u][z] = edge
            else:
                if x != y or x in leaves:
                    raise AssertionError("A singleton must occur at one point")
                u = new(None)
                leaves[x] = u
                tree[u][z] = None
            tree[z][u] = slot
    for k, lines in blocks.items():
        parts[node[k]] = Cubic(lines)
    return tree, parts, leaves


def transfer(piece, a, b):
    """Count a blocked, free or forced-swapped step between two slots."""
    straight = piece.check(((a, 0), (b, 0), (a, 1), (b, 1)))
    swapped = piece.check(((a, 0), (b, 1), (a, 1), (b, 0)))
    return (
        int(not (straight or swapped)),
        int(straight and swapped),
        int(swapped and not straight),
    )


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def subtract(x, y):
    return tuple(a - b for a, b in zip(x, y))


def bit(i, j):
    for b, (u, v, w, x) in enumerate(PAIRINGS):
        if {i, j} in ({u, v}, {w, x}):
            return 1 << b
    raise AssertionError("Bad terminal pair")


class UniformBlob:
    def __init__(self, vertices, g):
        local = {x: i for i, x in enumerate(vertices)}
        edges = [
            (u, local[y])
            for u, x in enumerate(vertices)
            for y in g[x]
            if y in local and u < local[y]
        ]
        tree, parts, leaves = make_tree(len(vertices), edges)
        self.tree, self.parts = tree, parts
        self.leaf = {vertices[i]: u for i, u in leaves.items()}
        root = next(i for i, p in enumerate(parts) if p is not None)
        self.nav = nav = TreeIndex(tree, root)
        self.prefix = [(0, 0, 0)] * len(tree)
        for child in nav.order[1:]:
            u = nav.parent[child]
            if u != root:
                step = transfer(parts[u], tree[u][child], tree[u][nav.parent[u]])
                self.prefix[child] = add(self.prefix[u], step)

    def slot(self, u, v):
        return self.tree[u][self.nav.hop(u, v)]

    def steps(self, x, y):
        """Compose the turns strictly inside the x to y path."""
        z = self.nav.lca(x, y)
        counts = (0, 0, 0)
        for endpoint in (x, y):
            if endpoint != z:
                child = self.nav.hop(z, endpoint)
                counts = add(
                    counts, subtract(self.prefix[endpoint], self.prefix[child])
                )
        if z not in (x, y):
            counts = add(
                counts, transfer(self.parts[z], self.slot(z, x), self.slot(z, y))
            )
        blocked, free, swap = counts
        if blocked:
            return ()
        return (0, 1) if free else (swap % 2,)

    def start(self, u, v, a, b):
        """Which port at the u end of the through slot can serve a?"""
        i, j, k = self.slot(u, a), self.slot(u, b), self.slot(u, v)
        return [
            x
            for x in (0, 1)
            if self.parts[u].check(((i, 0), (k, x), (j, 0), (k, 1 - x)))
        ]

    def query(self, marks):
        leaves = [self.leaf[x] for x in marks]
        split = self.nav.split(*leaves)
        if split is None:
            u = self.nav.median(*leaves[:3])
            slots = [(self.slot(u, x), 0) for x in leaves]
            return sum(
                1 << i
                for i, p in enumerate(PAIRINGS)
                if self.parts[u].check(tuple(slots[j] for j in p))
            )
        ia, ib, ic, id_ = PAIRINGS[split]
        a, b, c, d = (leaves[i] for i in (ia, ib, ic, id_))
        x, y = self.nav.median(a, b, c), self.nav.median(c, d, a)
        left = self.start(x, y, a, b)
        right = self.start(y, x, c, d)
        answer = 1 << split
        for turn in self.steps(x, y):
            for i in left:
                for j in right:
                    answer |= bit(ia, id_ if i ^ j ^ turn else ic)
        return answer


class UniformOracle(QuartetOracle):
    table = UniformBlob

    def stats(self):
        return {
            "vertices": len(self.g),
            "taxa": len(self.taxa),
            "level": self.level,
            "reduced_tree_nodes": len(self.tree),
            "pieces": [
                type(piece).__name__
                for t in self.tables.values()
                for piece in t.parts
                if piece is not None
            ],
        }


if __name__ == "__main__":
    main(UniformOracle)
