"""Check induced restrictions and consensus using paths and labelled graph isomorphism."""
from itertools import combinations
from pathlib import Path
from random import Random
import sys

import networkx as nx

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'algorithm'))
from local import Net, graft, local, parse


def graph(net):
    result = nx.DiGraph()
    result.add_nodes_from(net.vertices(), label=None, root=False)
    result.add_edges_from(net.edges)
    result.nodes[net.root]['root'] = True
    for taxon, leaf in net.leaves.items():
        result.nodes[leaf]['label'] = taxon
    return result


def same(first, second):
    return nx.is_isomorphic(first, second, node_match=lambda a, b: a == b)


def restrict(net, selected):
    root = next(v for v in net if net.nodes[v]["root"])
    paths = {x: list(nx.all_simple_paths(net, root, x)) for x in selected}
    common = set.intersection(*(set(path) for seq in paths.values() for path in seq))
    first = next(iter(paths.values()))[0]
    anchor = next(x for x in reversed(first) if x in common)
    reduced = nx.DiGraph()
    for seq in paths.values():
        for path in seq:
            nx.add_path(reduced, path[path.index(anchor):])
    while True:
        unary = next((x for x in reduced if reduced.in_degree(x) == 1 and
                      reduced.out_degree(x) == 1), None)
        if unary is None:
            if reduced.out_degree(anchor) != 1:
                break
            new_root = next(reduced.successors(anchor))
            reduced.remove_node(anchor)
            anchor = new_root
        else:
            parent = next(reduced.predecessors(unary))
            child = next(reduced.successors(unary))
            reduced.remove_node(unary)
            reduced.add_edge(parent, child)
    for x in reduced:
        reduced.nodes[x].update(net.nodes[x], root=(x == anchor))
    return reduced


def is_star(g):
    return all(g.nodes[a]['root'] for a, _ in g.edges)


def cactus(net):
    g = graph(net)
    assert nx.is_directed_acyclic_graph(g)
    assert nx.descendants(g, net.root) == set(g) - {net.root}
    assert set(net.leaves.values()) == {v for v in g if g.out_degree(v) == 0}
    assert all(g.in_degree(v) <= 2 and g.out_degree(v) != 1 for v in g)
    cycles = list(map(set, nx.cycle_basis(g.to_undirected())))
    assert all(len(a & b) <= 1 for a, b in combinations(cycles, 2))


def gall(side, below):
    # The direct arm and the side arm meet at a reticulation.
    pieces = graft([side, below])
    _, children = pieces.maps()
    _, _, descendants = pieces.information()
    side_root = next(x for x in children[0] if descendants[x] == set(side.leaves))
    below_root = next(x for x in children[0] if x != side_root)
    arm, reticulation = max(pieces.vertices()) + 1, max(pieces.vertices()) + 2
    pieces.edges.difference_update({(0, side_root), (0, below_root)})
    pieces.edges.update({(0, arm), (arm, side_root), (0, reticulation),
                         (arm, reticulation), (reticulation, below_root)})
    return pieces


def random_net(taxa, rng):
    if len(taxa) == 1:
        return Net(0, set(), {taxa[0]: 0})
    taxa = list(taxa)
    rng.shuffle(taxa)
    cut = rng.randrange(1, len(taxa))
    left = random_net(taxa[:cut], rng)
    right = random_net(taxa[cut:], rng)
    return gall(left, right) if rng.randrange(3) else graft([left, right])


def main():
    rng = Random(653)
    labels = set(range(6))
    samples = [random_net(list(labels), rng) for _ in range(24)]
    for net in samples:
        cactus(net.compress())
        original = graph(net)
        for subset in combinations(labels, 4):
            four = net.restrict(subset)
            for selected in combinations(subset, 3):
                oracle = restrict(original, [net.leaves[t] for t in selected])
                assert same(oracle, graph(net.restrict(selected)))
                assert same(oracle, graph(four.restrict(selected)))
    for first, second in zip(samples[::2], samples[1::2]):
        output = local([first, second])
        cactus(output.compress())
        for selected in combinations(labels, 3):
            a = restrict(graph(first), [first.leaves[t] for t in selected])
            b = restrict(graph(second), [second.leaves[t] for t in selected])
            if not is_star(a) and same(a, b):
                observed = restrict(graph(output), [output.leaves[t] for t in selected])
                assert same(a, observed)

    leaves = [Net(0, set(), {x: 0}) for x in range(4)]
    left = gall(leaves[0], leaves[1])
    voters = [graft([left, graft(leaves[2:])]),
              graft([left, gall(*leaves[2:])])]
    output = local(voters)
    assert same(graph(output), graph(graft([left, *leaves[2:]])))
    assert same(graph(output.restrict({0, 1})), graph(left))
    cactus(output.compress())
    for voter in voters:
        assert same(graph(voter), graph(parse(voter.compress().data())))

    binets = [gall(*leaves[:2]), graft(leaves[:2])]
    assert same(graph(local(binets)), graph(binets[1]))
    assert same(graph(local([binets[0]])), graph(binets[0]))
    print('Independent path-based projectivity, cactus, lock, and small-profile checks passed.')


if __name__ == '__main__':
    main()
