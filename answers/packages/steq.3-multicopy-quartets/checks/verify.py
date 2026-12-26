"""Exact synthetic checks for the multicopy quartet and separation formulas."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from multicopy import (inferred_separation, mean_separation, modal_quartet,
                       pair, quartet_profile, recover_species_tree,
                       separation_matrix, topologies)


def tree(nested):
    graph = {}
    labels = {}

    def add(child):
        v = len(graph)
        graph[v] = []
        if isinstance(child, str):
            labels[v] = child
        else:
            for subtree in child:
                u = add(subtree)
                graph[v].append(u)
                graph[u].append(v)
        return v

    add(nested)
    return graph, labels


def distances(graph, from_v):
    parent = {from_v: None}
    d = {from_v: 0}
    queue = [from_v]
    for u in queue:
        for v in graph[u]:
            if v != parent[u]:
                d[v] = d[u] + 1
                parent[v] = u
                queue.append(v)
    return d


def split_choice(d, taxa):
    sums = [sum(d[u][v] for u, v in t) for t in topologies(taxa)]
    least = min(sums)
    return sums.index(least) if sums.count(least) == 1 else None


def direct(graph, labels):
    by_species = defaultdict(list)
    for v, label in labels.items():
        by_species[label].append(v)
    species = sorted(by_species)
    d = {v: distances(graph, v) for v in labels}
    sep = {p: F(0) for p in combinations(species, 2)}
    profiles = {}
    for taxa in combinations(species, 4):
        counts = [0, 0, 0]
        units = list(product(*(by_species[s] for s in taxa)))
        for leaves in units:
            found = split_choice(d, leaves)
            if found is not None:
                counts[found] += 1
        profiles[taxa] = [F(v, len(units)) for v in counts]
        for (a, b), (c, e) in topologies(taxa):
            p = profiles[taxa][topologies(taxa).index(((a, b), (c, e)))]
            for s, t in product((a, b), (c, e)):
                sep[pair(s, t)] += p
    return profiles, sep


def random_tree(rng, labels):
    forest = list(labels)
    while len(forest) > 3:
        d = rng.randint(2, min(4, len(forest) - 1))
        parts = tuple(forest.pop(rng.randrange(len(forest))) for _ in range(d))
        forest.append(parts)
    return tree(tuple(forest))


def centroid_recovery():
    n = 18
    taxa = tuple(f"{i:02}" for i in range(n))
    rng = Random(6107)
    replicates = 30
    for _ in range(replicates):
        # Build a binary tree instead of resolving test multifurcations.
        forest = list(taxa)
        while len(forest) > 3:
            forest.append(tuple(forest.pop(rng.randrange(len(forest))) for _ in range(2)))
        graph, labels = tree(tuple(forest))
        by_label = {s: u for u, s in labels.items()}
        metric = {s: {t: d[v] for t, v in by_label.items()}
                  for s, u in by_label.items() for d in [distances(graph, u)]}
        recorded = []

        def oracle(q):
            recorded.append(q)
            return topologies(q)[split_choice(metric, q)]

        new_tree, new_labels = recover_species_tree(list(reversed(taxa)), oracle)
        new_metric = inferred_separation(new_tree, new_labels)
        assert new_metric == direct(graph, labels)[1]
        assert len(recorded) <= (n - 3) * (2 * n - 6).bit_length()
    return replicates


def incomplete_loci():
    layouts = ((('a', 'b'), ('c', 'd'), 'e'), (('a', 'b'), 'c', 'd'),
               ('b', ('c', 'd'), 'e'), ('a', ('c', 'd'), 'e'),
               (('a', 'b'), 'd', 'e'), (('a', 'b'), 'c', 'e'))

    def copies(node):
        if isinstance(node, str):
            return (node, (node, node)) if node in 'ace' else (node, node)
        return tuple(copies(child) for child in node)

    complete = tree(layouts[0])
    loci = [tree(copies(layout)) for layout in layouts[1:]]
    graph, labels = recover_species_tree(tuple('edcba'), lambda q: modal_quartet(lambda: iter(loci), q))
    assert inferred_separation(graph, labels) == direct(*complete)[1]
    averaged = mean_separation(loci)
    for s, t in averaged:
        occupied = [direct(*locus)[1][s, t] for locus in loci
                    if {s, t} <= set(locus[1].values())]
        assert averaged[s, t] == sum(occupied) / len(occupied)


def expected_msc():
    # The six-taxon species caterpillar of Rhodes Remark 17, with finite
    # positive branch lengths specified by rational exp(-length).
    x = z = w = F(1, 64)
    y = F(63, 64)
    intervals = {'a': {1: x, 2: y, 3: z, 4: w},
                 'b': {1: x, 2: y, 3: z, 4: w},
                 'c': {2: y, 3: z, 4: w},
                 'd': {3: z, 4: w},
                 'e': {4: w}, 'f': {}}
    leaves = tuple(intervals)
    survivals = {}
    for a, b in combinations(leaves, 2):
        survivals[a, b] = F(1)
        for rank in intervals[a].keys() ^ intervals[b].keys():
            survivals[a, b] *= intervals[a].get(rank, intervals[b].get(rank))
    expected = {p: F(0) for p in combinations(leaves, 2)}
    for q in combinations(leaves, 4):
        qt = topologies(q)
        values = [survivals[a, b] * survivals[c, d] for (a, b), (c, d) in qt]
        first, other, last = sorted(values, reverse=True)
        assert first > other == last
        ratio = other / first
        u = F(isqrt(ratio.numerator), isqrt(ratio.denominator))
        assert u * u == ratio
        p = [1 - 2 * u / 3 if value == first else u / 3 for value in values]
        for ((a, b), (c, d)), probability in zip(qt, p):
            for s, t in product((a, b), (c, d)):
                expected[pair(s, t)] += probability
    q = tuple('acde')
    sums = [sum(expected[u, v] for u, v in topology) for topology in topologies(q)]
    assert sums == [F(8821, 1024), F(26657, 3072), F(6574145, 786432)], sums
    return sums


def distinct_taxa_and_raw_zero():
    graph, labels = tree((('a', 'b'), 'c', 'd'))
    assert quartet_profile(graph, labels, iter('abcd')) == (1, 0, 0)
    assert quartet_profile(graph, labels, 'abce') is None
    assert inferred_separation(graph, labels)['a', 'b'] == 0
    for operation in (
        lambda: quartet_profile(graph, labels, 'aabc'),
        lambda: recover_species_tree('aabc', lambda _: None),
    ):
        try:
            operation()
        except ValueError:
            pass
        else:
            raise AssertionError("quartet operations require distinct species")


def main():
    distinct_taxa_and_raw_zero()
    rng = Random(83100)
    count = 0
    for _ in range(300):
        s = rng.randint(4, 7)
        species = [chr(97 + i) for i in range(s)]
        graph, labels = random_tree(rng, species + rng.choices(species, k=rng.randrange(10)))
        direct_profiles, direct_sep = direct(graph, labels)
        assert separation_matrix(graph, labels) == direct_sep
        for q, observed in direct_profiles.items():
            profile = quartet_profile(graph, labels, q)
            assert tuple(observed) == profile
            assert all(isinstance(value, F) for value in profile)
        count += len(direct_profiles)
    incomplete_loci()
    assert quartet_profile(*tree(('a', 'b', 'c', 'd')), tuple('abcd')) == (0, 0, 0)
    print(f"{count} exact quartet profiles from 300 synthetic multicopy trees")
    print(f"{centroid_recovery()} exact 18-species centroid reconstructions")
    print("Pairwise occupancy and centroid recovery checked on incomplete multicopy loci")
    print(f"Positive-edge MSC counterexample: {expected_msc()}")


if __name__ == "__main__":
    main()
