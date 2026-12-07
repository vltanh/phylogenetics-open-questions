"""Check bicomb support and elimination with unordered descendant sets."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from math import factorial


def subsets(labels):
    for size in range(len(labels) + 1):
        yield from (frozenset(part) for part in combinations(sorted(labels), size))


@cache
def hierarchies(labels):
    if len(labels) == 1:
        return (frozenset({labels}),)
    return tuple(
        left | right | {labels}
        for part in subsets(labels)
        if min(labels) in part and part != labels
        for left in hierarchies(part)
        for right in hierarchies(labels - part)
    )


def join_arms(left, right):
    clusters = {frozenset((*left, *right))}
    for arm in (left, right):
        clusters.update(frozenset({label}) for label in arm)
        clusters.update(frozenset(arm[:i]) for i in range(2, len(arm) + 1))
    return frozenset(clusters)


def restrict(clusters, labels):
    return frozenset(cluster & labels for cluster in clusters if cluster & labels)


def is_giraffe(clusters):
    return any(len(cluster) == 4 for cluster in clusters) and (
        sum(len(cluster) == 2 for cluster in clusters) == 2
    )


def allocation_law(labels, marker=None):
    weights = Counter()
    for side in subsets(labels):
        other = labels - side
        a, b = len(side), len(other)
        if marker is None:
            # Integrate the two side-allocation probabilities over a uniform marker.
            weight = Fraction(1, factorial(a + b + 1))
        else:
            weight = marker**a * (1 - marker)**b / (factorial(a) * factorial(b))
        for left in permutations(side):
            for right in permutations(other):
                weights[join_arms(left, right)] += weight
    assert weights.total() == 1
    return weights


def pair_joint(weights, survivors, pair):
    joint = Counter()
    for tree, probability in weights.items():
        if pair in tree:
            joint[restrict(tree, survivors)] += probability
    return joint


def check():
    balanced = join_arms((0, 1), (2, 3))
    survivor = frozenset(range(4))

    for size in range(1, 8):
        labels = frozenset(range(size))
        five_subsets = [frozenset(part) for part in combinations(sorted(labels), 5)]
        restricted_support = {
            tree
            for tree in hierarchies(labels)
            if not any(is_giraffe(restrict(tree, part)) for part in five_subsets)
        }
        assert restricted_support == allocation_law(labels).keys()

    group = frozenset({4, 6})
    full = survivor | group
    uniform = allocation_law(full)
    joint = pair_joint(uniform, survivor, group)
    marginal = allocation_law(survivor)
    assert joint.total() == Fraction(2, 21)
    assert joint[balanced] == Fraction(2, 315)
    assert joint == Counter({tree: joint.total() * mass for tree, mass in marginal.items()})

    central_marker = Fraction(1, 2)
    central_joint = pair_joint(allocation_law(full, central_marker), survivor, group)
    central_marginal = allocation_law(survivor, central_marker)
    assert central_joint[balanced] / central_joint.total() != central_marginal[balanced]

    giraffe = join_arms((0, 1), (2, 3)) | {frozenset({4}), frozenset(range(5))}
    trees = hierarchies(frozenset(range(5)))
    assert giraffe in trees
    assert Fraction(1, len(trees)) == Fraction(1, 105)
    weights = {
        tree: Fraction(2**4, factorial(5) * factor_product(tree)) for tree in trees
    }
    assert sum(weights.values()) == 1 and weights[giraffe] == Fraction(1, 90)
    print("Bicomb support, the labelled witnesses, and a pair-elimination contrast agree.")


def factor_product(tree):
    product = 1
    for cluster in tree:
        if len(cluster) > 1:
            product *= len(cluster) - 1
    return product


if __name__ == "__main__":
    check()
