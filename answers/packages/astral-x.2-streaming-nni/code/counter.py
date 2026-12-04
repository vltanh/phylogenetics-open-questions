"""Dynamic counts of four-color quartet resolutions on a fixed binary gene tree."""
from collections import Counter
from functools import lru_cache


def leaf_color(color):
    return 1 << color, 0


EMPTY = (0, 0)
SPLITS = ((15, 3), (15, 5), (15, 9))


@lru_cache(maxsize=None)
def join(left, right):
    """Combine colors and remember a rooted triple cherry or a quartet split."""
    a, ca = left
    b, cb = right
    if a & b:
        return None
    if not a:
        return right
    if not b:
        return left
    union = a | b
    n = union.bit_count()
    if n == 2:
        return union, 0
    if n == 3:
        return union, a if a.bit_count() == 2 else b
    cherry = ca if a.bit_count() == 3 else cb if b.bit_count() == 3 else a
    return union, cherry if cherry & 1 else 15 ^ cherry


def combine(a, b):
    result = Counter()
    for x, u in a.items():
        for y, v in b.items():
            z = join(x, y)
            if z is not None:
                result[z] += u * v
    return result


def fixed_transform(light):
    matrix = {}
    for old in STATES:
        row = combine({old: 1}, light)
        if row:
            matrix[old] = row
    return matrix


def compose(outer, inner):
    if outer is None:
        return inner
    if inner is None:
        return outer
    result = {}
    for state, distribut in inner.items():
        out = Counter()
        for tmp, count in distribut.items():
            for final, ways in outer.get(tmp, {}).items():
                out[final] += count * ways
        if out:
            result[state] = out
    return result


STATES = (
    EMPTY,
    *((mask, 0) for mask in range(1, 15) if mask.bit_count() in (1, 2)),
    *((mask, cherry) for mask in range(1, 15) if mask.bit_count() == 3
      for cherry in range(1, 15) if cherry.bit_count() == 2 and mask & cherry == cherry),
    *SPLITS
)


class PathProduct:
    """Matrices from path head to tail. A tail is the constant applied to EMPTY."""
    def __init__(self, matrices):
        size = 1 << (len(matrices) - 1).bit_length()
        self.size = size
        self.tree = [None] * (2 * size)
        self.tree[size:size + len(matrices)] = matrices
        for i in reversed(range(1, size)):
            self.tree[i] = compose(self.tree[2*i], self.tree[2*i+1])

    def assign(self, index, matrix):
        i = self.size + index
        self.tree[i] = matrix
        while i > 1:
            i //= 2
            self.tree[i] = compose(self.tree[2*i], self.tree[2*i+1])

    @property
    def result(self):
        return self.tree[1][EMPTY]


def rooted(adjacency, root, excluded=None):
    parent = {root: excluded}
    children = {}
    order = [root]
    for u in order:
        children[u] = tuple(sorted(v for v in adjacency[u] if v != parent[u]))
        for v in children[u]:
            parent[v] = u
            order.append(v)
    return parent, children, order


def root_on_edge(adjacency, first):
    graph = {i: set(row) for i, row in adjacency.items()}
    second = next(iter(graph[first]))
    root = max(graph) + 1
    graph[first].remove(second)
    graph[second].remove(first)
    graph[first].add(root)
    graph[second].add(root)
    graph[root] = {first, second}
    return graph, root


class GeneCounter:
    def __init__(self, adjacency, taxa, color):
        graph, self.root = root_on_edge(adjacency, next(iter(taxa)))
        self.parent, children, order = rooted(graph, self.root)
        self.heavy = {}
        self.light = {}
        sizes = {}
        for u in reversed(order):
            sizes[u] = 1 + sum(sizes[v] for v in children[u])
            if u not in taxa:
                left, right = sorted(children[u], key=lambda v: (-sizes[v], v))
                self.heavy[u], self.light[u] = left, right
        self.path_of = {}
        self.chains = {}
        self.slot = {}
        for h in reversed(order):
            parent = self.parent[h]
            if parent is not None and self.heavy[parent] == h:
                continue
            chain = [h]
            while chain[-1] in self.heavy:
                chain.append(self.heavy[chain[-1]])
            matrices = []
            for u in chain:
                self.path_of[u] = h
                self.slot[u] = len(matrices)
                if u in taxa:
                    matrices.append({EMPTY: {EMPTY: 1, leaf_color(color[taxa[u]]): 1}})
                else:
                    matrices.append(fixed_transform(self.chains[self.light[u]].result))
            self.chains[h] = PathProduct(matrices)

    def paint(self, leaf, color):
        matrix = {EMPTY: {EMPTY: 1, leaf_color(color): 1}}
        while leaf is not None:
            head = self.path_of[leaf]
            path = self.chains[head]
            path.assign(self.slot[leaf], matrix)
            leaf = self.parent[head]
            if leaf is not None:
                matrix = fixed_transform(path.result)

    def values(self):
        root = self.chains[self.root].result
        return tuple(root.get(k, 0) for k in SPLITS)


class ForestCounter:
    def __init__(self, genes, initial):
        self.occurrences = {taxon: [] for taxon in initial}
        self.values = [0, 0, 0]
        for graph, taxa in genes:
            if len(taxa) < 4:
                continue
            counter = GeneCounter(graph, taxa, initial)
            for i, name in taxa.items():
                self.occurrences[name].append((counter, i))
            for j, v in enumerate(counter.values()):
                self.values[j] += v
        self.colors = dict(initial)
        self.recolors = Counter()

    def paint(self, name, color):
        if self.colors[name] == color:
            return
        self.colors[name] = color
        self.recolors[name] += 1
        for counter, v in self.occurrences[name]:
            old = counter.values()
            counter.paint(v, color)
            for i, new in enumerate(counter.values()):
                self.values[i] += new - old[i]
