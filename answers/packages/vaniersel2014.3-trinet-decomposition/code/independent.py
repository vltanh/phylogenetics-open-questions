"""Check local extraction against direct paths and undirected components."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from random import Random

from check import add_reticulation, isomorphic, parity_network, random_tree
from decompose import Network, decompose


def paths_from(network, source, target):
    @cache
    def paths(vertex):
        if vertex == target:
            return ((vertex,),)
        return tuple((vertex, *path) for parent, child in network.arcs
                     if parent == vertex for path in paths(child))

    return paths(source)


def restrict(network, labels):
    paths_by_leaf = {label: paths_from(network, network.root, network.leaves[label])
                     for label in labels}
    paths = [path for group in paths_by_leaf.values() for path in group]
    stable = set.intersection(*(set(path) for path in paths))
    root = next(vertex for vertex in reversed(paths[0]) if vertex in stable)
    suffixes = [path[path.index(root):] for path in paths]
    arcs = {edge for path in suffixes for edge in zip(path, path[1:])}
    while True:
        incoming = Counter(v for _, v in arcs)
        outgoing = Counter(u for u, _ in arcs)
        suppressed = next((v for v in sorted(outgoing) if outgoing[v] == 1 and
                           (v == root or incoming[v] == 1)), None)
        if suppressed is None:
            break
        edge = next((u, v) for u, v in arcs if u == suppressed)
        arcs.remove(edge)
        if suppressed == root:
            root = edge[1]
        else:
            entered = next((u, v) for u, v in arcs if v == suppressed)
            arcs.remove(entered)
            arcs.add((entered[0], edge[1]))
    return Network(root, arcs, {label: network.leaves[label] for label in labels})


def components(vertices, arcs):
    owner = {v: v for v in vertices}

    def find(v):
        while owner[v] != v:
            v = owner[v]
        return v

    for u, v in arcs:
        owner[find(v)] = find(u)
    return {v: find(v) for v in vertices}


def independent_blocks(network):
    bridges = set()
    for edge in network.arcs:
        u, v = edge
        parsed = components(network.vertices, network.arcs - {edge})
        if parsed[u] != parsed[v]:
            bridges.add(edge)
    owner = components(network.vertices, network.arcs - bridges)
    exits = defaultdict(set)
    internal = defaultdict(set)
    labels = {}
    for (u, v) in bridges:
        exits[owner[u]].add((u, v))
    for edge in network.arcs - bridges:
        internal[owner[edge[0]]].add(edge)
    for root in {network.root} | {v for _, v in bridges}:
        labels[root] = frozenset(k for k, leaf in network.leaves.items()
                                 if paths_from(network, root, leaf))
    return owner, exits, internal, labels


def check_graph(network):
    table = {frozenset(y): restrict(network, y) for y in combinations(network.leaves, 3)}
    for shift, (labels, graph) in enumerate(table.items(), start=1):
        translate = {v: 1000 * shift + i for i, v in enumerate(sorted(graph.vertices))}
        table[labels] = Network(translate[graph.root], {(translate[u], translate[v]) for u, v in graph.arcs},
                                {x: translate[v] for x, v in graph.leaves.items()})
    owner, exits, internal, labels = independent_blocks(network)
    hierarchy, chains, local = decompose(table)
    assert hierarchy == set(labels.values())
    expected_chains = defaultdict(list)
    for entry, cluster in labels.items():
        ports = exits[owner[entry]]
        if len(ports) == 1:
            _, v = next(iter(ports))
            expected_chains[cluster].append(Network(entry, internal[owner[entry]] | ports, {'*': v}))
        if len(ports) >= 2:
            representatives, restrictions = local[cluster]
            lookup = {min(labels[v]): v for _, v in ports}
            assert representatives == {key: labels[v] for key, v in lookup.items()}
            direct = Network(entry, internal[owner[entry]] | ports, lookup)
            keys = {frozenset(xs) for xs in combinations(lookup, min(3, len(lookup)))}
            assert set(restrictions) == keys
            for key in keys:
                assert isomorphic(restrict(direct, key), restrictions[key])
    for cluster, actual in chains.items():
        expected = expected_chains[cluster]
        order = {g.root: sum(bool(paths_from(network, h.root, g.root)) for h in expected)
                 for g in expected}
        expected.sort(key=lambda shape: order[shape.root])
        assert len(expected) == len(actual)
        assert all(isomorphic(want, found) for want, found in zip(expected, actual))


def attach_unary(network, edge, rank):
    offsets = {
        2: [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)],
        3: [(0, 1), (0, 3), (1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (4, 5)],
    }[rank]
    start = max(network.vertices) + 1
    tail, head = edge
    attached = {(start + u, start + v) for u, v in offsets}
    last = start + max(v for _, v in offsets)
    return Network(network.root, network.arcs - {edge} | attached | {(tail, start), (last, head)},
                   network.leaves)


def main():
    rng = Random(305119)
    for n in range(3, 8):
        for trial in range(18):
            graph = random_tree(rng, n)
            for _ in range(trial % 8):
                graph = add_reticulation(rng, graph)
            edge = rng.choice(sorted(graph.arcs))
            entry = max(graph.vertices) + 1
            graph = attach_unary(graph, edge, 3)
            graph = attach_unary(graph, (edge[0], entry), 2)
            check_graph(graph)
    cherry = Network(0, {(0, 1), (0, 2), (1, 3), (1, 4)}, {'x': 3, 'y': 4, 'z': 2})
    with_unary = attach_unary(cherry, (0, 1), 2)
    _, _, internal, _ = independent_blocks(restrict(with_unary, ('x', 'y')))
    assert not internal
    _, _, internal, _ = independent_blocks(restrict(with_unary, ('x', 'z')))
    assert len(internal) == 1
    odd, even = parity_network(1), parity_network(0)
    for graph in (odd, even):
        check_graph(graph)
        owner, exits, _, _ = independent_blocks(graph)
        assert len(set(owner.values())) == 5 and len(exits[owner[graph.root]]) == 4
    for triple in combinations(odd.leaves, 3):
        assert isomorphic(restrict(odd, triple), restrict(even, triple))
    invariant = [sum(all(paths_from(graph, v, leaf) for leaf in graph.leaves.values())
                     for v in graph.vertices) for graph in (odd, even)]
    assert invariant == [3, 4]
    print('Direct path and component checks agree on local restrictions and ordered unary blocks')
    print('The parity witnesses agree on induced trinets and differ in an unlabelled invariant')


if __name__ == '__main__':
    main()
