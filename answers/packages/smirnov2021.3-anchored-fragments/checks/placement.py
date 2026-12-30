"""Recover ordered attachment groups on an unrooted binary backbone."""

from collections import defaultdict
from fractions import Fraction

from refine import Infeasible, refine


def adjacency(edges):
    graph = defaultdict(list)
    for a, b in edges:
        graph[a].append(b)
        graph[b].append(a)
    return dict(graph)


def index(edges):
    """Build a search over edges. Each branch retains its incident edge."""
    if len(edges) == 1:
        return edges[0]
    graph = adjacency(edges)
    root = next(iter(graph))
    parent = {root: root}
    order = [root]
    for v in order:
        for x in graph[v]:
            if x != parent[v]:
                order.append(x)
                parent[x] = v
    size = dict.fromkeys(graph, 1)
    for v in reversed(order[1:]):
        size[parent[v]] += size[v]
    c = next(v for v in reversed(order) if 2 * size[v] >= len(graph))
    branches = {v: [] for v in graph[c]}
    toward = {c: c}
    route = {}
    queue = [c]
    for v in queue:
        for x in graph[v]:
            if x != toward[v]:
                toward[x] = v
                route[x] = x if v == c else route[v]
                queue.append(x)
    for a, b in edges:
        branches[route[a if toward[a] == b else b]].append((a, b))
    return c, {v: index(part) for v, part in branches.items()}


def levels(pairs, gap):
    """Group sorted estimates into true levels on the separation event."""
    groups = []
    for x, key in sorted(pairs, key=lambda entry: entry[0]):
        if not groups or x - groups[-1][0] > gap / 2:
            groups.append((x, []))
        groups[-1][1].append(key)
    return groups


class Backbone:
    """An undirected tree specified by edges with a fixed reporting orientation."""

    def __init__(self, edges):
        edges = list(map(tuple, edges))
        self.graph = g = adjacency(edges)
        if not edges or len(g) != len(edges) + 1 or any(len(g[v]) not in (1, 3) for v in g):
            raise ValueError("Expected an unrooted binary backbone")
        root = next(v for v in g if len(g[v]) == 1)
        parent = {root: root}
        order = [root]
        for v in order:
            for x in g[v]:
                if x not in parent:
                    order.append(x)
                    parent[x] = v
        if len(g) != len(order):
            raise ValueError("Backbone must be connected")
        self.reference = refs = {}
        for v in reversed(order[1:]):
            refs[parent[v], v] = (v if len(g[v]) == 1 else
                                   next(refs[v, x] for x in g[v] if x != parent[v]))
        for v in order[1:]:
            p = parent[v]
            refs[v, p] = (p if p == root else next(refs[p, x] for x in g[p] if x != v))
        self.search = index(edges)

    def place(self, fragment, distance):
        """Return edge, coordinate measured from its left anchor and depth."""
        def d(i, j):
            return Fraction(distance(i, j))

        item = self.search
        while isinstance(item[1], dict):
            v, branches = item
            directions = self.graph[v]
            a, b, c = [self.reference[v, i] for i in directions]
            ab, ac, bc = d(a, b), d(a, c), d(b, c)
            radii = ((ab + ac - bc) / 2, (ab + bc - ac) / 2, (ac + bc - ab) / 2)
            score = [d(fragment, i) - r for i, r in zip((a, b, c), radii)]
            next_dir = directions[score.index(min(score))]
            if score.count(min(score)) != 1 or next_dir not in branches:
                raise Infeasible("Cannot locate a single incident direction")
            item = branches[next_dir]
        u, v = item
        left, right = self.reference[v, u], self.reference[u, v]
        dl, dr, path = d(fragment, left), d(fragment, right), d(left, right)
        return item, (dl - dr + path) / 2, (dl + dr - path) / 2

    def recover(self, fragments, overlaps, distance, gap=0):
        """Return edge -> ordered (coordinate, witness, alternative) triples.

        With a positive separation gap, trees have ordinal depths. The
        reported coordinate is a representative estimate for the group.
        """
        gap = Fraction(gap)
        if gap < 0:
            raise ValueError("Separation must be nonnegative")
        placements = defaultdict(list)
        depths = {}
        for i in fragments:
            if i in depths or i in self.graph:
                raise ValueError("Backbone and fragment identifiers must be distinct")
            edge, x, depths[i] = self.place(i, distance)
            placements[edge].append((x, i))
        owner = {}
        groups = []
        for edge, placed in placements.items():
            for x, names in levels(placed, gap):
                for i in names:
                    owner[i] = len(groups)
                groups.append((edge, x, names, {}))
        for i, j in overlaps:
            if i == j:
                raise ValueError("Self pair")
            if owner[i] == owner[j]:
                h = (depths[i] + depths[j] - Fraction(distance(i, j))) / 2
                groups[owner[i]][3][i, j] = h
        result = defaultdict(list)
        for edge, x, names, known in groups:
            tips = {i: depths[i] for i in names}
            if gap:
                values = [(Fraction(0), (None, None))]
                values.extend((v, (tips, k)) for k, v in tips.items())
                values.extend((v, (known, k)) for k, v in known.items())
                for rank, (_, entries) in enumerate(levels(values, gap)):
                    for table, key in entries:
                        if table is None:
                            if rank:
                                raise Infeasible("Negative depth level")
                        else:
                            table[key] = rank
            result[edge].append((x, *refine(tips, known)))
        return dict(result)
