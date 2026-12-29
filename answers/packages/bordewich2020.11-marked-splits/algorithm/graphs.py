"""Finite coloured networks and certificates with string vertex names."""

from collections import deque
from dataclasses import dataclass
from typing import NamedTuple

from markers import maps, prune

Edge = tuple[str, str]
Tree = frozenset[Edge]
Taxa = frozenset[str]


class Rejected(ValueError):
    """A candidate violates a graph or display condition."""


def require(condition, reason):
    if not condition:
        raise Rejected(reason)


def fresh(used, prefix="@"):
    counter = 0
    while True:
        label = f"{prefix}{counter}"
        counter += 1
        if label not in used:
            used.add(label)
            yield label


def order(parents, children):
    degree = {v: len(ps) for v, ps in parents.items()}
    queue = deque(sorted(v for v, d in degree.items() if not d))
    result = []
    while queue:
        u = queue.popleft()
        result.append(u)
        for v in sorted(children[u]):
            degree[v] -= 1
            if not degree[v]:
                queue.append(v)
    require(len(result) == len(parents), "directed cycle")
    return result


def profile(root, tree, taxa, *, binary=False):
    parents, children = maps(root, tree)
    require(not parents[root] and len(children[root]) <= 1, "invalid planted root")
    require(root not in taxa and taxa, "missing tips or plant used as a tip")
    require(all(len(ps) == 1 for v, ps in parents.items() if v != root),
            "colour is not a directed tree")
    require({v for v, cs in children.items() if not cs} == taxa,
            "a tip is missing or a dead end survives")
    require(all(len(cs) <= 2 for cs in children.values()), "multifurcating colour")
    if binary:
        require(all(len(cs) == 2 for v, cs in children.items() if cs and v != root),
                "unary vertex in input tree")
    below = {}
    for v in reversed(order(parents, children)):
        below[v] = (frozenset({v}) if v in taxa
                    else frozenset().union(*(below[w] for w in children[v])))
    require(below[root] == taxa, "unreachable tip")
    return frozenset(s for s in below.values() if 1 < len(s) < len(taxa))


def suppress(root, edges):
    """Suppress unary nonroot vertices of a directed tree."""
    parent, child = maps(root, edges)
    nodes = {v for v in parent if v == root or len(child[v]) != 1}
    compact = set()
    for v in nodes - {root}:
        (u,) = parent[v]
        while u not in nodes:
            (u,) = parent[u]
        compact.add((u, v))
    return frozenset(compact)


def restricted(root, trees, taxa):
    return tuple(suppress(root, prune(root, tree, taxa)) for tree in trees)


@dataclass(frozen=True)
class Witness:
    root: str
    taxa: Taxa
    edges: Tree
    images: tuple[Tree, ...]

    @property
    def rank(self):
        return len(self.edges) + 1 - len(maps(self.root, self.edges)[0])

    @property
    def trees(self):
        return tuple(suppress(self.root, image) for image in self.images)

    def check(self, *, expected=None, limit=None, compact=False):
        parents, children = maps(self.root, self.edges)
        require(len(self.images) == 4, "expected a quartet of tree images")
        require(not parents[self.root] and len(children[self.root]) == 1, "plant")
        require(all(ps for v, ps in parents.items() if v != self.root), "extra root")
        require(all(len(cs) <= 2 for cs in children.values()), "too many children")
        if compact:
            require(all(len(cs) == 2 for v, cs in children.items() if cs and v != self.root),
                    "unary nonroot vertex")
        order(parents, children)
        require(frozenset().union(*self.images) == self.edges, "arc coverage")
        require({v for v, cs in children.items() if not cs} == self.taxa, "sink set")
        actual = tuple(profile(self.root, image, self.taxa) for image in self.images)
        if expected is not None:
            require(actual == tuple(expected), "clade comparison failed")
        if limit is not None:
            require(self.rank <= limit, "over budget")
        return self

    def ordinary(self):
        """Return binary network edges and images after removing the common plant."""
        self.check()
        expected = tuple(profile(self.root, t, self.taxa) for t in self.images)
        parents, _ = maps(self.root, self.edges)
        labels = fresh(set(parents), "@merge")
        path = {e: [e] for e in self.edges}
        for v in sorted(parents):
            ps = sorted(parents[v])
            if len(ps) < 2:
                continue
            cells = [next(labels) for _ in range(len(ps) - 1)]
            for i, u in enumerate(ps):
                strand = [u] + cells[max(i - 1, 0):] + [v]
                path[u, v] = list(zip(strand, strand[1:]))
        images = [{f for e in tree for f in path[e]} for tree in self.images]
        while True:
            edges = set().union(*images)
            parents, children = maps(self.root, edges)
            mid = next((v for v in sorted(parents) if len(parents[v]) == len(children[v]) == 1), None)
            if mid is None:
                break
            (u,), (w,) = parents[mid], children[mid]
            for tree in images:
                if (u, mid) in tree:
                    tree.remove((u, mid))
                    tree.remove((mid, w))
                    tree.add((u, w))
        Witness(self.root, self.taxa, frozenset(edges), tuple(map(frozenset, images))).check(
            expected=expected, limit=self.rank)
        (base,) = children[self.root]
        stem = (self.root, base)
        output = Binary(base, self.taxa, frozenset(edges - {stem}),
                        tuple(frozenset(t - {stem}) for t in images))
        output.check(self.root, expected, self.rank)
        return output


class Binary(NamedTuple):
    root: str
    taxa: Taxa
    edges: Tree
    images: tuple[Tree, ...]

    @property
    def rank(self):
        return len(self.edges) + 1 - len(maps(self.root, self.edges)[0])

    def check(self, plant, expected, limit):
        parents, children = maps(self.root, self.edges)
        require(plant not in parents, "plant retained as ordinary vertex")
        for v in parents:
            degrees = (len(parents[v]), len(children[v]))
            if v == self.root:
                require(degrees == ((0, 0) if len(self.taxa) == 1 else (0, 2)), "root degree")
            elif v in self.taxa:
                require(degrees == (1, 0), "tip degree")
            else:
                require(degrees in {(1, 2), (2, 1)}, "internal degree")
        stem = {(plant, self.root)}
        Witness(plant, self.taxa, self.edges | stem, tuple(t | stem for t in self.images)).check(
            expected=expected, limit=limit)
        return self
