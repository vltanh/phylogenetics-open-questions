"""Direct transition, connected-component, and quartet reconstruction checks."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import prod

from verify import SIX_BALANCED, SIX_PATH, configuration, falling, forest_partitions, quartet_scores
from verify import reconstruct_quartets, refines, topology_quartets


def leaf_pattern_law(k, root, retention, pairing):
    """Sum concrete Markov likelihoods over the state at the other internal vertex."""
    states = range(k)

    def edge(a, b, u):
        return u * (a == b) + (1 - u) / k

    law = defaultdict(Fraction)
    for leaves in product(states, repeat=4):
        for internal in states:
            parents = {i: root if i in pairing[0] else internal for i in range(4)}
            law[configuration(leaves)] += edge(root, internal, retention[-1]) * prod(
                edge(parents[i], leaves[i], retention[i]) for i in range(4)
            )
    assert sum(law.values()) == 1
    return law


def check_markov_quartets():
    k = 4
    retention = tuple(map(Fraction, ("2/3", "4/7", "1/3", "3/4", "5/6")))
    pairs = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
    for matching in pairs:
        law = leaf_pattern_law(k, 0, retention, matching)
        assert law == leaf_pattern_law(k, 2, retention, matching)
        edges = [(i, 4 + (i in matching[1]), retention[i]) for i in range(4)]
        edges.append((4, 5, retention[-1]))
        forest = forest_partitions(4, edges)
        for sigma, mass in law.items():
            assert mass / falling(k, len(sigma)) == sum(
                prob / k ** len(pi) for pi, prob in forest.items() if refines(pi, sigma)
            )
        for candidate in pairs:
            a, b = (sum(1 << i for i in pair) for pair in candidate)
            full = (1, 2, 4, 8)

            def value(parts):
                return law[tuple(sorted(parts))] / falling(k, len(parts))

            contrast = (
                value((a, b))
                - value((a, *(1 << i for i in candidate[1])))
                - value((b, *(1 << i for i in candidate[0])))
                + value(full)
            )
            expected = prod(retention[:-1]) * (1 - retention[-1]) / k ** 2
            assert contrast == (expected if matching == candidate else 0)


def path_edges(edges, source, target):
    pending = [(source, ())]
    visited = {source}
    while pending:
        node, path = pending.pop()
        if node == target:
            return frozenset(path)
        for edge, (a, b) in enumerate(edges):
            if node not in (a, b):
                continue
            neighbor = b if a == node else a
            if neighbor not in visited:
                visited.add(neighbor)
                pending.append((neighbor, path + (edge,)))
    raise ValueError("disconnected oracle tree")


def partition_histogram(size, edges):
    paths = {(i, j): path_edges(edges, i, j)
             for i, j in combinations(range(size), 2)}
    histogram = Counter()
    for mask in range(1 << len(edges)):
        kept = {i for i in range(len(edges)) if mask & (1 << i)}
        representatives = [
            min([j for j in range(i) if paths[j, i] <= kept] + [i])
            for i in range(size)
        ]
        histogram[configuration(representatives)] += 1
    return histogram


def check_six_leaf_trees():
    for tree in (SIX_PATH, SIX_BALANCED):
        histogram = partition_histogram(6, tree)
        assert len(histogram) == 89
        weight = 1 << len(tree)
        reversed_tree = tuple((b, a, Fraction(1, 2)) for a, b in reversed(tree))
        assert forest_partitions(6, reversed_tree) == {
            parts: Fraction(value, weight) for parts, value in histogram.items()
        }
        quartets = topology_quartets(6, tree)
        recovered = reconstruct_quartets(6, quartets)
        lengths = {
            (i, j): len(path_edges(tree, i, j)) for i, j in combinations(range(6), 2)
        }
        assert all(len(path_edges(recovered, i, j)) == d for (i, j), d in lengths.items())


def check_scope_errors():
    invalid = [
        lambda: topology_quartets(4, ((i, 4) for i in range(4))),
        lambda: quartet_scores(((0, 1, 2, 3, 4),), 5, 4),
    ]
    for unresolved in invalid:
        try:
            unresolved()
        except ValueError:
            continue
        raise AssertionError("invalid binary topology or alphabet was accepted")


if __name__ == "__main__":
    check_markov_quartets()
    check_six_leaf_trees()
    check_scope_errors()
