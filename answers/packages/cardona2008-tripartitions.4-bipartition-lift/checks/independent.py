"""Independent adjacency canonicalization for small synthetic labelled DAGs."""

from collections import Counter
from itertools import permutations, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "implementation"))
from distance import RootedDAG, distance, isomorphic


def canonical(network):
    leaves = sorted(network.labels, key=network.labels.__getitem__)
    if network.root in leaves:
        return (network.labels[network.root], ())
    fixed = [network.root, *leaves]
    inner = set(network.order).difference(fixed)
    return tuple(network.labels[leaf] for leaf in leaves), min(
        tuple((u, v) in network.arcs for u, v in product((*fixed, *tail), repeat=2))
        for tail in permutations(inner)
    )


def random_dag(rng, n):
    arcs = {(rng.randrange(v), v) for v in range(1, n)}
    arcs.update((u, v) for u in range(n) for v in range(u + 1, n) if rng.randrange(4) == 0)
    leaves = sorted(set(range(n)) - {u for u, _ in arcs})
    taxa = list(range(len(leaves)))
    rng.shuffle(taxa)
    names = rng.sample(range(100), n)
    return RootedDAG.from_arcs(((names[u], names[v]) for u, v in arcs),
                               {names[v]: x for v, x in zip(leaves, taxa)})


def tree_subnetworks(network):
    signatures = {}
    for vertex in reversed(network.order):
        if vertex in network.labels:
            signatures[vertex] = network.labels[vertex]
        else:
            signatures[vertex] = tuple(sorted(signatures[w] for w in network.children[vertex]))
    return Counter(signatures.values())


def test_source_conventions():
    labels = {0: 0, 1: 1, 2: 2, 3: 3}
    first = RootedDAG.from_arcs([(6, 4), (6, 5), (4, 0), (4, 1), (5, 2), (5, 3)], labels)
    second = RootedDAG.from_arcs([(6, 4), (6, 5), (4, 0), (4, 2), (5, 1), (5, 3)], labels)
    assert distance(first, second) == 4
    a, b = tree_subnetworks(first), tree_subnetworks(second)
    assert sum((a - b).values()) + sum((b - a).values()) == 6
    assert canonical(first) != canonical(second)


def check():
    rng = Random(1276)
    samples = [random_dag(rng, rng.randrange(1, 8)) for _ in range(80)]
    # Add renamed copies after scrambling the order of the vertex identifiers.
    for network in tuple(samples):
        names = dict(zip(network.order, rng.sample(range(500, 600), len(network.order))))
        samples.append(RootedDAG.from_arcs(((names[u], names[v]) for u, v in network.arcs),
                                         {names[v]: taxon for v, taxon in network.labels.items()}))
    indexed = [(network, canonical(network)) for network in samples]
    for (a, ac), (b, bc) in product(indexed, repeat=2):
        if len(a.labels) != len(b.labels):
            continue
        assert isomorphic(a, b) == (ac == bc)
        assert (distance(a, b) == 0) == (ac == bc)
        assert (distance(a, b, use_multiplicities=True) == 0) == (ac == bc)
    test_source_conventions()


if __name__ == "__main__":
    check()
    print("Labelled adjacency canonicalization agrees with both metric lifts")
