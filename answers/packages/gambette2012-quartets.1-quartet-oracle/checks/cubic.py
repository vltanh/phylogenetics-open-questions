"""Marked-edge queries in cubic three-edge-connected multigraphs.

The reference cut finder tries every pair of deleted edges. Once the atom
and zone data are built, no graph search is needed for a query.
"""

from itertools import combinations

import networkx as nx

from navigation import TreeIndex
from oracle import adjacency, bridges


def noncrossing(places):
    """Test the pairing of positions 0,1 against 2,3 on an oriented face."""
    a, b, c, d = places
    lo, hi = sorted((a, b))
    return (lo < c < hi) == (lo < d < hi)


def fan(marks, endpoints, pole):
    """Orient each doubled edge from the common pole."""
    if len({e for e, _ in marks}) != 2:
        return True
    (e, i), (f, j) = marks[:2]
    return e == f or (i ^ int(endpoints[e][0] != pole)) == (
        j ^ int(endpoints[f][0] != pole)
    )


def three_shores(n, edges):
    """Root at zero and return only nontrivial shores away from zero."""
    g = adjacency(n, edges)
    cuts = set()
    for (a, b), (c, d) in combinations(edges, 2):
        if len({a, b, c, d}) != 4:
            continue
        g[a].remove(b)
        g[b].remove(a)
        g[c].remove(d)
        g[d].remove(c)
        for u, v in bridges(g):
            if len({a, b, c, d, u, v}) == 6:
                cuts.add(
                    frozenset((tuple(sorted((a, b))), tuple(sorted((c, d))), (u, v)))
                )
        g[a].add(b)
        g[b].add(a)
        g[c].add(d)
        g[d].add(c)
    universe = set(range(n))
    for cut in cuts:
        seen, todo = {0}, [0]
        for u in todo:
            for v in g[u]:
                if v not in seen and tuple(sorted((u, v))) not in cut:
                    seen.add(v)
                    todo.append(v)
        if len(seen) == n:
            raise AssertionError("Listed shore is not separated")
        yield universe - seen


def atom_tree(n, edges):
    """Use the laminar inclusion tree of the rooted three-edge cuts."""
    shores = [set(range(n)), *sorted(three_shores(n, edges), key=len, reverse=True)]
    tree = [set() for _ in shores]
    home = [0] * n
    for node in range(1, len(shores)):
        parents = {home[v] for v in shores[node]}
        if len(parents) != 1:
            raise AssertionError("Crossing minimum cuts")
        p = next(iter(parents))
        tree[p].add(node)
        tree[node].add(p)
        for v in shores[node]:
            home[v] = node
    return tree, home


def contract_planar(tree, home, plane):
    """Group adjacent planar atoms and leave each nonplanar atom alone."""
    index = TreeIndex(tree)
    coarse = [set()]
    which = [0] * len(tree)
    for v in index.order[1:]:
        u = index.parent[v]
        if plane[u] and plane[v]:
            which[v] = which[u]
        else:
            which[v] = len(coarse)
            coarse[which[u]].add(which[v])
            coarse.append({which[u]})
    return coarse, [which[x] for x in home]


def projections(tree, home, edges):
    """Keep the original edge label on each copy along its occurrence path.

    Negative vertex numbers refer to the replaced neighbor on that side.
    """
    index = TreeIndex(tree)
    tops = []
    graphs = [nx.Graph() for _ in tree]
    incidence = [{} for _ in tree]
    for e, (u, v) in enumerate(edges):
        a, b = home[u], home[v]
        top = index.lca(a, b)
        tops.append(top)
        path, tail = [], []
        while a != top:
            path.append(a)
            a = index.parent[a]
        while b != top:
            tail.append(b)
            b = index.parent[b]
        path.append(top)
        path.extend(reversed(tail))
        for i, z in enumerate(path):
            x = u if i == 0 else -1 - path[i - 1]
            y = v if i + 1 == len(path) else -1 - path[i + 1]
            if x == y or graphs[z].has_edge(x, y):
                raise AssertionError("Projection is not simple")
            graphs[z].add_edge(x, y, label=e)
            incidence[z][e] = (x, y)
    if any(len(g) < 4 or any(g.degree(v) != 3 for v in g) for g in graphs):
        raise AssertionError("Projection is not cubic")
    return index, tops, incidence, graphs


def face_records(graph, ends):
    plane, cyclic = nx.check_planarity(graph)
    if not plane:
        return None
    records = {e: {} for e in ends}
    seen = set()
    for u, v in cyclic.edges:
        if (u, v) in seen:
            continue
        face = cyclic.traverse_face(u, v, seen)
        for pos, (x, y) in enumerate(zip(face, face[1:] + face[:1])):
            e = graph[x][y]["label"]
            records[e][u, v] = (pos, int(ends[e][0] != x))
    if any(len(t) != 2 for t in records.values()):
        raise AssertionError("Each edge should have two incident faces")
    return records


class Cubic:
    """Test two disjoint paths on ordered marks in an oriented edge list."""

    def __init__(self, edges):
        vertices = sorted({v for edge in edges for v in edge})
        index = {x: i for i, x in enumerate(vertices)}
        edges = [(index[x], index[y]) for x, y in edges]
        self.edges = edges
        self.bond = len(vertices) == 2
        if self.bond:
            if len(edges) != 3 or any(x == y for x, y in edges):
                raise ValueError("Expected a triple bond")
            return
        tree, home = atom_tree(len(vertices), edges)
        _, _, _, atoms = projections(tree, home, edges)
        self.atoms = len(atoms)
        plane = [nx.check_planarity(a)[0] for a in atoms]
        coarse, base = contract_planar(tree, home, plane)
        self.tree, self.tops, self.ends, zones = projections(coarse, base, edges)
        self.faces = [face_records(g, t) for g, t in zip(zones, self.ends)]

    def check(self, marks):
        """Each mark consists of its edge label and a rank of zero or one."""
        if self.bond:
            return fan(marks, self.edges, 0)
        z = max((self.tops[e] for e, _ in marks), key=self.tree.depth.__getitem__)
        ends = self.ends[z]
        if any(e not in ends for e, _ in marks):
            return True
        records = self.faces[z]
        if records is None:
            common = set.intersection(*(set(ends[e]) for e, _ in marks))
            return not common or fan(marks, ends, next(iter(common)))
        for f in records[marks[0][0]]:
            if all(f in records[e] for e, _ in marks):
                positions = []
                for e, i in marks:
                    pos, reverse = records[e][f]
                    positions.append((pos, i ^ reverse))
                if not noncrossing(positions):
                    return False
        return True
