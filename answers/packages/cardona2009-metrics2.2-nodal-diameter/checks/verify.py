"""Exhaustive diameter and equality checks for up to seven leaves."""

from collections import defaultdict
from functools import cache
from itertools import combinations, permutations
from math import factorial, prod
import json


@cache
def trees(taxa):
    """Build unordered binary trees, placing the least label on the left."""
    if len(taxa) == 1:
        return taxa
    first, *other = taxa
    taxa_set = set(taxa)
    return tuple(
        (left, right)
        for k in range(len(other))
        for group in combinations(other, k)
        for left in trees((first, *group))
        for right in trees(tuple(sorted(taxa_set.difference((first, *group)))))
    )


def shape(tree):
    if isinstance(tree, int):
        return "()"
    return "(" + "".join(sorted(map(shape, tree))) + ")"


def comb(order):
    leaf, *tail = order
    if not tail:
        return leaf
    remaining = comb(tail)
    return (leaf, remaining) if leaf < min(tail) else (remaining, leaf)


def root_paths(tree, path=(), result=None):
    if result is None:
        result = {}
    if isinstance(tree, int):
        result[tree] = path
    else:
        for bit, child in enumerate(tree):
            root_paths(child, (*path, bit), result)
    return result


def split_profile(tree, taxa):
    paths = root_paths(tree)
    return tuple(
        len(paths[i]) - next(
            (k for k, (a, b) in enumerate(zip(paths[i], paths[j])) if a != b),
            min(len(paths[i]), len(paths[j])),
        )
        for i in taxa
        for j in taxa
        if i != j
    )


def subtree_sizes(tree):
    if isinstance(tree, int):
        return (1,)
    left = subtree_sizes(tree[0])
    right = subtree_sizes(tree[1])
    return (left[0] + right[0], *left, *right)


def root_suppression(tree, n):
    """Calculate edge-side sizes after the two root edges become one edge."""
    left = subtree_sizes(tree[0])
    right = subtree_sizes(tree[1])
    split = left[0] * right[0]
    sides = (left[0], *left[1:], *right[1:])
    assert len(sides) == 2 * n - 3
    for k in range(2, n // 2 + 1):
        assert sum(min(a, n - a) >= k for a in sides) <= n - 2 * k + 1
    return split, sum(a * (n - a) for a in sides)


def verify(n):
    taxa = tuple(range(n))
    all_trees = trees(taxa)
    assert len(all_trees) == prod(range(1, 2 * n - 2, 2))
    grouped = defaultdict(list)
    for tree in all_trees:
        grouped[shape(tree)].append(tree)
    profiles = {tree: split_profile(tree, taxa) for tree in all_trees}
    assert len(set(profiles.values())) == len(all_trees)

    opposite = defaultdict(set)
    for order in permutations(taxa):
        opposite[comb(order)].add(comb(order[::-1]))
    expected_diameter = (n**3 - 7 * n + 6) // 3
    actual_diameter = 0
    ordered_extremizers = 0
    for group in grouped.values():
        representative = group[0]
        target = profiles[representative]
        if n >= 3:
            split, terminal_wiener = root_suppression(representative, n)
            assert sum(target) == split + terminal_wiener
            assert terminal_wiener <= n * (n - 1) + sum(
                k * (n - k) for k in range(2, n - 1)
            )
        actual = set()
        for other, profile in profiles.items():
            distance = sum(abs(a - b) for a, b in zip(target, profile))
            actual_diameter = max(actual_diameter, distance)
            if distance == expected_diameter:
                actual.add(other)
        assert actual == opposite.get(representative, set())
        ordered_extremizers += len(group) * len(actual)

    assert actual_diameter == expected_diameter
    assert ordered_extremizers == (factorial(n) if n >= 3 else 1)
    return {
        "leaves": n,
        "labelled_trees": len(all_trees),
        "shapes": len(grouped),
        "representative_pairs_checked": len(all_trees) * len(grouped),
        "diameter": actual_diameter,
        "ordered_extremizers": ordered_extremizers,
    }


if __name__ == "__main__":
    print(json.dumps([verify(n) for n in range(1, 8)], indent=2))
