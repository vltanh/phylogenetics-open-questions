#!/usr/bin/env python3
"""Independent checks and an exact sampler for compatible tip orderings.

Trees are nested pairs; leaves carry distinct names. The verifier tests the
original terminal-attachment rule by deleting the last tip in a proposed order.
It does not merely evaluate the counting recurrence twice.
"""

from __future__ import annotations

from functools import cache
from itertools import permutations
from math import comb, factorial
from random import Random


def leaves(tree):
    if not isinstance(tree, tuple):
        return (tree,)
    return leaves(tree[0]) + leaves(tree[1])


def count(tree):
    if not isinstance(tree, tuple):
        return 1
    left, right = tree
    a, b = len(leaves(left)), len(leaves(right))
    return 2 * comb(a + b - 2, a - 1) * count(left) * count(right)


def hook_product(tree):
    if not isinstance(tree, tuple):
        return 1
    return (len(leaves(tree)) - 1) * hook_product(tree[0]) * hook_product(tree[1])


def delete_terminal_birth(tree, name):
    """Reverse one allowed attachment, or raise ValueError if impossible."""
    if not isinstance(tree, tuple):
        raise ValueError("last arriving leaf has no sibling")
    left, right = tree
    if left == name:
        if isinstance(right, tuple):
            raise ValueError("birth was on an internal edge")
        return right
    if right == name:
        if isinstance(left, tuple):
            raise ValueError("birth was on an internal edge")
        return left
    if name in leaves(left):
        return delete_terminal_birth(left, name), right
    return left, delete_terminal_birth(right, name)


def compatible_by_deletion(tree, order):
    if len(order) != len(set(order)) or set(order) != set(leaves(tree)):
        return False
    try:
        for name in reversed(order[1:]):
            tree = delete_terminal_birth(tree, name)
    except ValueError:
        return False
    return tree == order[0]


def sample_order(tree, rng):
    """Uniform over all compatible orders, by the proved product bijection.

    Costs O(n^2) list work in the worst case, O(n log n) on complete balanced
    trees. No rejection and no numerical approximation are used.
    """
    def label(subtree, ranks):
        if not isinstance(subtree, tuple):
            return {subtree: ranks[0]}
        left, right = subtree
        a = len(leaves(left))
        first = rng.randrange(2)
        left_tail = set(rng.sample(ranks[2:], a - 1))
        left_ranks = [ranks[first]] + [r for r in ranks[2:] if r in left_tail]
        right_ranks = [ranks[1 - first]] + [r for r in ranks[2:] if r not in left_tail]
        return label(left, left_ranks) | label(right, right_ranks)

    ranks = label(tree, list(range(len(leaves(tree)))))
    return tuple(sorted(ranks, key=ranks.get))


@cache
def shapes(n):
    """All non-plane binary shapes; () represents a tip."""
    if n == 1:
        return ((),)
    result = set()
    for a in range(1, n):
        for left in shapes(a):
            for right in shapes(n - a):
                result.add(tuple(sorted((left, right), key=repr)))
    return tuple(sorted(result, key=repr))


def name_shape(shape):
    counter = iter(range(10**6))

    def visit(s):
        if not s:
            return next(counter)
        return visit(s[0]), visit(s[1])

    return visit(shape)


def perfect(height):
    if height == 0:
        return ()
    child = perfect(height - 1)
    return child, child


def verify():
    rng = Random(20261129)
    trees_checked = 0
    permutations_checked = 0
    for n in range(1, 8):
        for shape in shapes(n):
            tree = name_shape(shape)
            observed = sum(compatible_by_deletion(tree, p) for p in permutations(leaves(tree)))
            assert observed == count(tree)
            assert observed * hook_product(tree) == 2 ** (n - 1) * factorial(n - 1)
            for _ in range(5):
                assert compatible_by_deletion(tree, sample_order(tree, rng))
            trees_checked += 1
            permutations_checked += factorial(n)
    balanced8 = name_shape(perfect(3))
    observed = sum(compatible_by_deletion(balanced8, p) for p in permutations(leaves(balanced8)))
    assert observed == count(balanced8) == 10240
    permutations_checked += factorial(8)
    print(f"Independent terminal-deletion check: {trees_checked + 1} named topologies, "
          f"{permutations_checked} permutations; all passed.")
    print("Complete balanced tree counts:")
    for height in range(5):
        tree = name_shape(perfect(height))
        n, c = len(leaves(tree)), count(tree)
        assert factorial(n) <= 2 ** (n - 1) * c <= 2 ** (n - 1) * factorial(n)
        print(f"  n={n:2d}, C={c}, hooks={hook_product(tree)}")


if __name__ == "__main__":
    verify()
