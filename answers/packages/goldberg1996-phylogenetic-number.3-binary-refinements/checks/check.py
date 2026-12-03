#!/usr/bin/env python3
"""Exhaustively compare mask states with literal assignments and check the root example."""

from functools import lru_cache
from itertools import combinations, product
from random import Random


def leaves(tree):
    if isinstance(tree, int):
        return frozenset((tree,))
    return frozenset().union(*(leaves(child) for child in tree))


@lru_cache(None)
def rooted_binary_trees(taxa):
    if len(taxa) == 1:
        return (taxa[0],)
    trees = []
    for size in range(len(taxa) - 1):
        for extra in combinations(taxa[1:], size):
            left = (taxa[0],) + extra
            right = tuple(x for x in taxa if x not in left)
            trees.extend(product(rooted_binary_trees(left), rooted_binary_trees(right)))
    return tuple(trees)


def rooted_dollo_losses(tree, present):
    """Count loss branches under the least rooted clade containing present taxa."""
    if not present or isinstance(tree, int):
        return 0
    for child in tree:
        if present <= leaves(child):
            return rooted_dollo_losses(child, present)

    def below_gain(node):
        if present.isdisjoint(leaves(node)):
            return 1
        if isinstance(node, int):
            return 0
        return sum(below_gain(child) for child in node)

    return below_gain(tree)


def split_compatible(inside, outside, target_edges):
    for target_left, target_right in target_edges:
        if inside & target_left and inside & target_right and outside & target_left and outside & target_right:
            return False
    return True


def all_masks(size):
    return tuple(frozenset(choice) for count in range(size + 1)
                 for choice in combinations(range(size), count))


def mask_feasible(scaffold, allowed, target_edges, size):
    masks = all_masks(size)

    @lru_cache(None)
    def node_ok(node, inside, outside):
        if isinstance(node, int):
            return len(inside) == 1 and inside <= allowed[node]
        state = {(frozenset(), inside)}
        for child in node:
            successors = set()
            for prefix, remainder in state:
                for own in masks:
                    if not own <= remainder:
                        continue
                    for later in masks:
                        if own | later != remainder:
                            continue
                        other = outside | prefix | later
                        if (split_compatible(own, other, target_edges)
                                and node_ok(child, own, other)):
                            successors.add((prefix | own, later))
            state = successors
        return (inside, frozenset()) in state

    return any(node_ok(scaffold, inside, frozenset()) for inside in masks)


def enumerate_feasible(scaffold, allowed, target_edges):
    def splits(node):
        if isinstance(node, int):
            return
        for child in node:
            yield leaves(child)
            yield from splits(child)

    taxa = leaves(scaffold)
    domains = list(splits(scaffold))
    for assignment in product(*allowed):
        if all(split_compatible(frozenset(assignment[t] for t in side),
                                frozenset(assignment[t] for t in taxa - side), target_edges)
               for side in domains):
            return True
    return False


def target_splits(size, rng):
    parent = [0] + [rng.randrange(i) for i in range(1, size)]
    groups = [frozenset((i,)) for i in range(size)]
    for i in reversed(range(1, size)):
        groups[parent[i]] |= groups[i]
    return [(group, groups[0] - group) for group in groups[1:]]


def main():
    pairs = tuple(map(frozenset, combinations(range(4), 2)))
    trees = rooted_binary_trees(tuple(range(4)))
    assert len(trees) == 15
    assert all(any(rooted_dollo_losses(tree, pair) == 2 for pair in pairs) for tree in trees)
    for count in range(1, 4):
        star = tuple(range(count))
        assert all(rooted_dollo_losses(star, present) <= 1 for present in all_masks(count))

    rng = Random(1996)
    outcomes = []
    for _ in range(96):
        n = rng.randrange(4, 7)
        size = rng.randrange(2, 5)
        scaffold = tuple(range(n)) if rng.randrange(2) else (0, (1, 2), tuple(range(3, n)))
        edges = target_splits(size, rng)
        allowed = [frozenset(v for v in range(size) if rng.randrange(3) == 0)
                   or frozenset((rng.randrange(size),)) for _ in range(n)]
        result = mask_feasible(scaffold, allowed, edges, size)
        assert result == enumerate_feasible(scaffold, allowed, edges)
        outcomes.append(result)
    assert any(outcomes) and not all(outcomes)
    print(f"Checked {len(trees)} rooted four-taxon trees and {len(outcomes)} exact mask instances.")


if __name__ == "__main__":
    main()
