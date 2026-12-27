"""Rooted projections, marker recovery and distance on mixed multigraphs."""

from collections import Counter, defaultdict
from dataclasses import dataclass

from edge_support import Network
from mixed import convert, distance, link


@dataclass(frozen=True)
class Rooted:
    """Store every directed arc separately. The root is the crown, without a stem."""
    arcs: tuple[tuple[int, int], ...]
    taxa: dict[int, str]

    def describe(self):
        incoming = Counter()
        children = defaultdict(list)
        vertices = set()
        for u, v in self.arcs:
            if type(u) is not int or type(v) is not int:
                raise TypeError("vertex names must be integers")
            vertices.update((u, v))
            incoming[v] += 1
            children[u].append(v)
        roots = vertices - incoming.keys()
        if len(roots) != 1 or len(self.taxa) < 2:
            raise ValueError("supply a rooted DAG with distinct sampled tips")
        root, = roots
        if len(children[root]) < 2:
            raise ValueError("use a crown without a stem")
        if (set(self.taxa) != vertices - children.keys()
                or any(incoming[x] != 1 for x in self.taxa)
                or len(set(self.taxa.values())) != len(self.taxa)):
            raise ValueError("sinks must be the distinct labelled tips of indegree one")
        indegree, ready = incoming.copy(), [root]
        for u in ready:
            for v in children[u]:
                indegree[v] -= 1
                if not indegree[v]:
                    ready.append(v)
        if len(ready) != len(vertices):
            raise ValueError("the directed graph has a cycle")
        return root, children[root], {v for v in vertices if incoming[v] > 1}

    def directed(self):
        self.describe()
        return Network(self.arcs, self.taxa, self.arcs)

    def project(self):
        """Suppress the crown if binary and retain arcs pointing into hybrids."""
        root, children, hybrids = self.describe()
        if len(children) != 2:
            return Network(self.arcs, self.taxa, tuple(e for e in self.arcs if e[1] in hybrids))
        kept = tuple(e for e in self.arcs if e[0] != root)
        arrows = tuple(e for e in kept if e[1] in hybrids)
        u, v = children
        if u != v and u in hybrids and v in hybrids:
            raise ValueError("a binary crown cannot have distinct hybrid children")
        if u in hybrids:
            u, v = v, u
        if v in hybrids:
            arrows += ((u, v),)
        return Network(kept + ((u, v),), self.taxa, arrows)

    def mark(self, star):
        root, _, hybrids = self.describe()
        if star in self.taxa.values():
            raise ValueError("marker must be fresh")
        marker = max(u for edge in self.arcs for u in edge) + 1
        return Network(self.arcs + ((root, marker),), {**self.taxa, marker: star},
                       tuple(e for e in self.arcs if e[1] in hybrids))


def recover(network, star):
    """Direct the unmarked forest away from the crown and hybrid entries."""
    convert(network)
    marker, = (v for v, name in network.taxa.items() if name == star)
    markers = [(x, y) for x, y in network.edges if marker in (x, y)]
    if len(markers) != 1 or any(marker in e for e in network.hybrid_arcs):
        raise ValueError("marker must be an undirected pendant")
    x, y = markers[0]
    root = x if x != marker else y
    edges = Counter(link(False, u, v) for u, v in network.edges if marker not in (u, v))
    tips = {k: v for k, v in network.taxa.items() if k != marker}
    entries = Counter(v for u, v in network.hybrid_arcs)
    if root in entries or any(n < 2 for n in entries.values()):
        raise ValueError("invalid hybrid entry")
    edges.subtract(link(False, u, v) for u, v in network.hybrid_arcs)
    neighbors = defaultdict(list)
    for (_, u, v), count in edges.items():
        if not count:
            continue
        if count != 1:
            raise ValueError("invalid forest edge")
        neighbors[u].append(v)
        neighbors[v].append(u)
    oriented = list(network.hybrid_arcs)
    ready = [root, *entries]
    seen = set(ready)
    for u in ready:
        for v in neighbors[u]:
            if v not in seen:
                seen.add(v)
                ready.append(v)
                oriented.append((u, v))
    if len(oriented) != len(network.edges)-1:
        raise ValueError("the undirected part must be a forest with one entry per component")
    result = Rooted(tuple(oriented), tips)
    if result.describe()[0] != root:
        raise ValueError("unexpected crown")
    return result


def rooted_distance(first, second, semidirected=True, budget=2):
    """Keep positive batched projection costs. Charge one for other distinct roots."""
    d = distance(first.project(), second.project(), semidirected=semidirected, budget=budget)
    if d:
        return d
    return int(distance(first.directed(), second.directed()) > 0)
