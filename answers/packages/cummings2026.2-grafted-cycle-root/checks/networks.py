"""Test rooting against independently oriented and pruned semidirected graphs."""

from collections import defaultdict
from fractions import Fraction
from itertools import count, product
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from network import locate_global, locate_network
from verify import adaptive_bound

ROOT = -1


def examples():
    """Include a single-edge piece, ordinary forks, nested cycles and a caterpillar."""
    for nested in (False, True):
        fresh = count()
        cycles, bridges = [], []

        def draw(n):
            cycle = tuple(next(fresh) for _ in range(n))
            cycles.append(cycle)
            return cycle

        a, b, c, d = (draw(n) for n in (5, 6, 9, 11))
        fork = next(fresh)
        bridges.extend([(a[1], b[4]), (a[2], fork), (b[0] if nested else b[3], d[2])])
        path = [fork] + [next(fresh) for _ in range(24)]
        bridges.extend(zip(path, path[1:]))
        bridges.extend((v, next(fresh)) for v in path)
        bridges.append((path[-1], c[7]))
        if nested:
            child = draw(8)
            bridges.append((d[0], child[-1]))
        active = {v for p in bridges for v in p}
        bridges.extend((v, next(fresh)) for cycle in cycles for v in cycle if v not in active)
        yield cycles, bridges, ({a, b, c} if nested else {a, b, c, d})


    # Balanced bridge tree with a long cycle at each terminal.
    fresh = count()
    cycles, bridges = [], []

    def branch(parent, levels):
        if not levels:
            cycle = tuple(next(fresh) for _ in range(5 + len(cycles) % 4))
            bridges.append((parent, cycle[-1]))
            cycles.append(cycle)
            return
        child = next(fresh)
        bridges.append((parent, child))
        for _ in range(2):
            branch(child, levels-1)

    center = next(fresh)
    for height in (1, 2, 1):
        branch(center, height)
    bridges.extend((v, next(fresh)) for cycle in cycles for v in cycle[:-1])
    yield cycles, bridges, set(cycles)


def graph_edges(cycles, bridges):
    return bridges + [(v, w) for c in cycles for v, w in zip(c, c[1:]+c[:1])]


def direct(cycles, bridges, edge):
    """Give the root and each hybrid their own outward tree, rejecting collisions."""
    fixed = {frozenset((v, c[0])): c[0] for c in cycles for v in (c[1], c[-1])}
    adjacency, directed = defaultdict(list), {}
    for a, b in graph_edges(cycles, bridges):
        pin = fixed.get(frozenset((a, b)))
        split = frozenset((a, b)) == edge
        for u, v in ([(ROOT, a), (ROOT, b)] if split else [(a, b)]):
            length = 1 if split else 2
            if pin in (u, v):
                directed[u if u != pin else v, pin] = length
            else:
                adjacency[u].append((v, length))
                adjacency[v].append((u, length))

    visited = set()
    for source in [ROOT]+[c[0] for c in cycles]:
        if source in visited:
            return None
        visited.add(source)
        stack = [source]
        while stack:
            p = stack.pop()
            for v, length in adjacency[p]:
                if v not in visited:
                    visited.add(v)
                    directed[p, v] = length
                    stack.append(v)
    assert set(adjacency) <= visited
    return directed


def prune(arcs, taxa):
    """Trace all parents, lower the stem and suppress every unary chain."""
    retain, pending = {}, list(taxa)
    while pending:
        v = pending.pop()
        for (a, b), length in arcs.items():
            if b == v and (a, b) not in retain:
                retain[a, b] = length
                pending.append(a)
    children, parents = defaultdict(list), defaultdict(list)
    for a, b in retain:
        children[a].append(b)
        parents[b].append(a)
    critical = {v for v in children if len(children[v]) == 2 or len(parents[v]) == 2}
    root = ROOT
    while root not in critical:
        root, = children[root]
    assert len(critical) == 6 and len(children[root]) == 2
    reduced = {}
    for p in critical:
        for w in children[p]:
            length, v = retain[p, w], w
            while v not in critical and v not in taxa:
                child, = children[v]
                length += retain[v, child]
                v = child
            assert (p, v) not in reduced
            reduced[p, v] = length

    labels = {root: ROOT}
    for i, taxon in enumerate(taxa):
        parent, = [p for p, v in reduced if v == taxon]
        if parent == root:
            parent, = [w for p, w in reduced if p == root and w != taxon]
        assert parent not in labels
        labels[parent] = i
    return {(labels[p], labels[v]): n for (p, v), n in reduced.items() if v in critical}


def project(arcs, taxa, edges):
    reduced = prune(arcs, taxa)
    index, = [i for i, row in enumerate(edges) if set(row) == set(reduced)]
    z = Fraction(1, 2**(6*reduced[ROOT, index+1])) if index < 4 else None
    return index, z, reduced


def run():
    from replay_quintets import EDGES
    from kingman import T, X, quintet
    from transversal import root_response
    from functools import cache
    import sympy as sp

    @cache
    def exact(index, lengths):
        values = dict(zip(X[1:], (sp.Rational(1, 2**n) for n in lengths)))
        values[T] = sp.Rational(5 if index == 8 else 2, 7)
        return root_response(p.xreplace(values) for p in maps[index])

    maps = [quintet(i) for i in range(9)]
    for cycles, bridges, top in examples():
        admitted = set()
        for edge in map(frozenset, graph_edges(cycles, bridges)):
            directed = direct(cycles, bridges, edge)
            if directed is None:
                continue
            admitted.add(edge)
            for adaptive, centroid in product((True, False), repeat=2):
                calls = []

                def decode(taxa):
                    assert len(set(taxa)) == 5
                    calls.append(taxa)
                    i, z, row = project(directed, taxa, EDGES)
                    response = exact(i, tuple(row[e] for e in EDGES[i]))
                    assert response == (i, z)
                    return response

                result = locate_network(cycles, bridges, decode,
                                        adaptive=adaptive, centroid=centroid)
                assert result == edge, (edge, result)
                limit = sum(adaptive_bound(len(c)) if adaptive else ceil((len(c)-1)/4)
                            for c in top)
                if len(calls) > limit:
                    reached = set(edge)
                    for _ in range(len(bridges)):
                        for v, w in bridges:
                            if v in reached or w in reached:
                                reached.update((v, w))
                    size = len(reached)-1
                    extra = 2*(size-1).bit_length() if centroid else (size-1)//2
                    assert len(calls) <= limit+extra
        degrees = defaultdict(int)
        for u, v in graph_edges(cycles, bridges):
            degrees[u] += 1
            degrees[v] += 1
        taxa = sum(d == 1 for d in degrees.values())
        assert 3*len(top)+2 <= taxa
        assert len(admitted) <= 2*taxa + 2*((taxa-2)//3) - 3
        for edge in admitted:
            directed = direct(cycles, bridges, edge)
            calls = []

            def response(taxa):
                assert len(set(taxa)) == 5
                calls.append(taxa)
                i, z, row = project(directed, taxa, EDGES)
                decoded = exact(i, tuple(row[e] for e in EDGES[i]))
                assert decoded == (i, z)
                return decoded

            answer = locate_global(cycles, bridges, response)
            assert answer == edge, (answer, edge)
            assert len(calls) <= 2 * (len(admitted)-1).bit_length()
        for c in cycles:
            for v, w in zip(c, c[1:]+c[:1]):
                assert (frozenset((v, w)) in admitted) == (c in top)
    print("PASS pruned quintets, nested cycles, incidence directions, bridge probes and global plans")


if __name__ == "__main__":
    run()
