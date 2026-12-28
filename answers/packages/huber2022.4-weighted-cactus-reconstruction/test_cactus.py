"""Independent exact checks on labelled, weighted graphs (including path ties)."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

import networkx as nx

from cactus import factor_lengths, reconstruct_cactus


def partitions(n):
    for degree in range(1, n + 1):
        for xs in product(range(4), repeat=degree):
            if list(xs) == sorted(xs):
                yield xs


def physical_network(arities, mode, rng):
    """Expand a randomly chosen pendant branch at each step; arities are unrooted."""
    skeleton = nx.Graph()
    skeleton.add_edge(0, 1)
    tips = {1}
    for i, degree in enumerate(arities, 1):
        v = rng.choice(sorted(tips))
        tips.remove(v)
        new = -i
        parent, = skeleton[v]
        skeleton.remove_edge(parent, v)
        skeleton.add_edge(parent, new)
        for _ in range(degree - 2):
            vnew = max(k for k in skeleton if k >= 0) + 1
            skeleton.add_edge(new, vnew)
            tips.add(vnew)
        skeleton.add_edge(new, v)
        tips.add(v)
    labels = sorted(k for k in skeleton if k >= 0)
    graph = nx.Graph()
    graph.add_nodes_from(labels)
    sockets = {}
    vertex = len(labels)

    def weight():
        if mode == "constant":
            return Fraction(1)
        if mode == "ties":
            return Fraction(rng.randrange(1, 4), 2)
        return Fraction(rng.randrange(1, 30), rng.randrange(1, 10))

    for v in skeleton:
        neighbors = list(skeleton[v])
        if v >= 0:
            sockets[v, neighbors[0]] = v
        elif len(neighbors) == 3:
            for w in neighbors:
                sockets[v, w] = vertex
            vertex += 1
        else:
            rng.shuffle(neighbors)
            ports = list(range(vertex, vertex + len(neighbors)))
            for i, w in enumerate(neighbors):
                sockets[v, w] = ports[i]
                graph.add_edge(ports[i], ports[(i + 1) % len(ports)], length=weight())
            vertex += len(ports)
    for v, w in skeleton.edges:
        graph.add_edge(sockets[v, w], sockets[w, v], length=weight())
    return labels, graph


def check_host(arities, mode, rng):
    labels, graph = physical_network(arities, mode, rng)
    records = {}
    for a, b in combinations(labels, 2):
        records[a, b] = [sum(graph[u][v]["length"] for u, v in zip(path, path[1:]))
                         for path in nx.all_simple_paths(graph, a, b)]
        rng.shuffle(records[a, b])
    rng.shuffle(labels)
    result = reconstruct_cactus(labels, records)
    restored = nx.Graph()
    restored.add_weighted_edges_from(result.edges, weight="length")
    nx.set_node_attributes(graph, {i: i for i in labels}, "taxon")
    nx.set_node_attributes(restored, dict(enumerate(labels)), "taxon")
    assert nx.is_isomorphic(graph, restored,
        node_match=nx.algorithms.isomorphism.categorical_node_match("taxon", None),
        edge_match=nx.algorithms.isomorphism.categorical_edge_match("length", None))
    assert len(result.cycles) == sum(d >= 4 for d in arities)


def main():
    factor_cases = 0
    for gaps in partitions(5):
        observed = [Fraction(1, 3) + sum(a for a, active in zip(gaps, flags) if active)
                    for flags in product((False, True), repeat=len(gaps))]
        assert factor_lengths(sorted(observed)) == Counter(gaps)
        factor_cases += 1
    rng = Random(299)
    families = [[], [3], [3, 3, 3], [4], [5], [4, 4], [6, 4], [3, 4, 3, 4],
                [4, 4, 4], [5, 4, 5, 4], [3, 4, 6, 3, 5], [4, 4, 4, 4, 4]]
    for family, mode, _ in product(families, ("constant", "ties", "rational"), range(3)):
        check_host(family, mode, rng)
    try:
        factor_lengths([1, 2, 3, 6])
    except ValueError:
        pass
    else:
        raise AssertionError("accepted an impossible subset-sum histogram")
    print(f"{factor_cases} subset-sum multisets and {len(families)*9} labelled weighted graph isomorphisms passed.")


if __name__ == "__main__":
    main()
