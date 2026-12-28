"""Check the full output graph on small and irregular source profiles."""

from itertools import combinations, product
from random import Random

from verify import brute_splits, coverage_supertree, labels, side_sets, tree_from_edges


def inspect_tree(tree):
    assert tree.leaves and len(set(tree.leaves.values())) == len(tree.leaves)
    assert sum(map(len, tree.neighbors)) == 2 * (len(tree.neighbors) - 1)
    for i, adjacent in enumerate(tree.neighbors):
        assert len(set(adjacent)) == len(adjacent)
        assert all(i != j and i in tree.neighbors[j] for j in adjacent)
        if i in tree.leaves:
            assert len(adjacent) == (0 if len(tree.leaves) == 1 else 1)
        else:
            assert len(adjacent) >= 3
    visited = set()
    pending = [0]
    while pending:
        i = pending.pop()
        if i not in visited:
            visited.add(i)
            pending.extend(tree.neighbors[i])
    assert visited == set(range(len(tree.neighbors)))


def independently_grown_tree(taxa, rng):
    """Insert each new leaf along an edge, then contract random internal edges."""
    leaves = {i: label for i, label in enumerate(taxa)}
    if len(taxa) == 1:
        return tree_from_edges([], leaves)
    edges = [(0, 1)]
    for leaf in range(2, len(taxa)):
        position = rng.randrange(len(edges))
        u, v = edges[position]
        fork = 100 + leaf
        edges[position] = (u, fork)
        edges.extend(((v, fork), (leaf, fork)))
    for kept, removed in tuple(edges):
        if kept in leaves or removed in leaves or (kept, removed) not in edges:
            continue
        if rng.randrange(3) == 0:
            edges = [tuple(kept if n == removed else n for n in edge)
                     for edge in edges if edge != (kept, removed)]
    return tree_from_edges(edges, leaves)


def compare(profile):
    expected_labels = frozenset.union(*(labels(tree) for tree in profile))
    expected_splits = brute_splits(profile)
    tree = coverage_supertree(profile)
    inspect_tree(tree)
    assert labels(tree) == expected_labels
    assert side_sets(tree) == expected_splits


def main():
    rng = Random(12743)
    subsets = [entry for n in (1, 2) for entry in combinations(range(4), n)]
    for small_pair in product(subsets, repeat=2):
        compare([independently_grown_tree(taxa, rng) for taxa in small_pair])
    for _ in range(120):
        profile = [independently_grown_tree(rng.sample(range(10), rng.randint(1, 8)), rng)
                   for _ in range(rng.randint(1, 5))]
        compare(profile)
        rng.shuffle(profile)
        compare(profile)


if __name__ == "__main__":
    main()
