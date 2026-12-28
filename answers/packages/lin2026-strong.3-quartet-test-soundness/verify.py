"""Independent finite checks for exact quartet distance and bad quintet density."""

from functools import cache
from itertools import combinations, permutations
from math import comb


def quartet_in_order(order, subset):
    """Index (0,1,2) of the smallest taxon's partner in the displayed quartet."""
    ordered = sorted(subset, key=order.index)
    pair = ordered[:2] if min(subset) in ordered[:2] else ordered[2:]
    return sorted(subset)[1:].index(next(x for x in pair if x != min(subset)))


def tree_words():
    labels = tuple(range(5))
    return {
        tuple(quartet_in_order(order, tuple(x for x in labels if x != i)) for i in labels)
        for order in permutations(labels)
    }


def cyclic(q):
    a, b, c, d = q
    return int(a // 3 < b // 3 == c // 3 < d // 3 and b % 3 == 0 and c % 3 == 2)


def local_word(q, z):
    return tuple(q(z[:i] + z[i + 1 :]) for i in range(len(z)))


def optimum(n, full_system):
    """Maximize agreement over all unrooted trees by rooting at leaf n-1.

    A clade split witnesses a quartet exactly when it separates its two pairs.
    Bitwise union across clades counts each agreeing quartet once.
    """
    quads = list(combinations(range(n), 4))
    split_agreement = {}
    for mask in range(1, 1 << (n - 1)):
        agrees = 0
        for index, q in enumerate(quads):
            a, b, c, d = q
            partners = (b, c, d)
            partner = partners[full_system(q)]
            pair_side = (mask >> a) & 1
            if all(((mask >> x) & 1) == (pair_side if x in (a, partner) else 1 - pair_side) for x in q):
                agrees |= 1 << index
        split_agreement[mask] = agrees

    @cache
    def tree_agreements(mask):
        if mask & (mask - 1) == 0:
            return [0]
        results = []
        anchor = mask & -mask
        part = (mask - 1) & mask
        while part:
            if part & anchor:
                left = tree_agreements(part)
                right = tree_agreements(mask ^ part)
                split = split_agreement[mask]
                results.extend(ls | rs | split for ls in left for rs in right)
            part = (part - 1) & mask
        return results

    scores = tree_agreements((1 << (n - 1)) - 1)
    return len(quads) - max(score.bit_count() for score in scores), len(scores)


def verify():
    valid = tree_words()
    assert len(valid) == 15
    assert all(sum(x != y for x, y in zip(a, b)) >= 2 for a, b in combinations(valid, 2))
    for t in range(2, 10):
        n = 3 * t
        disagreements = sum(cyclic(q) != 0 for q in combinations(range(n), 4))
        bad = 0
        for z in combinations(range(n), 5):
            a, b, c, d, e = z
            central = a // 3 < b // 3 == c // 3 == d // 3 < e // 3
            incompatible = local_word(cyclic, z) not in valid
            assert incompatible == central
            bad += incompatible
        assert disagreements == bad == 9 * comb(t, 3)
        print(f"n={n:2}  cyclic family: {disagreements} changes, {bad} bad quintets")

    n = 9
    distance, trees = optimum(n, cyclic)
    assert trees == 135135 and distance == 9
    print(f"n={n:2}  exhaustive closest-tree score: {distance} changes across {trees} labelled trees")

    for n in range(5, 9):
        qstar = tuple(range(4))
        flip = lambda q: int(q == qstar)
        bad = sum(local_word(flip, z) not in valid for z in combinations(range(n), 5))
        assert bad == n - 4 and optimum(n, flip)[0] == 1
    print("Single-edit sharpness verified by exhaustive tree search for 5 through 8 taxa.")


if __name__ == "__main__":
    verify()
