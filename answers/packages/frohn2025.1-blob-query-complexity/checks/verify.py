"""Independent exact-oracle checks of the concrete implementation.

These are implementation checks, not the proof of the asymptotic theorem.
Each oracle is the quartet unanimity oracle of an explicit finite tree family.
No floating-point decisions are used.
"""

from itertools import combinations
from math import log2
import random

from reconstruct import Reconstructor, split, tree_splits


def binary_trees(n):
    """All labelled unrooted binary trees, once each, by leaf insertion."""
    if n == 2:
        yield {0: {1}, 1: {0}}
        return
    for old in binary_trees(n - 1):
        edges = [(u, v) for u in old for v in old[u] if u < v]
        for u, v in edges:
            tree = {w: set(ns) for w, ns in old.items()}
            fresh = 2 - n
            tree[u].remove(v)
            tree[v].remove(u)
            tree[u].add(fresh)
            tree[v].add(fresh)
            tree[fresh] = {u, v, n - 1}
            tree[n - 1] = {fresh}
            yield tree


def quartet_from_splits(splits, quartet):
    q = set(quartet)
    for s in splits:
        a, b = s
        a, b = set(a) & q, set(b) & q
        if len(a) == len(b) == 2:
            return split(a, b)
    raise AssertionError("A binary tree resolves every quartet")


def check_family(family, n, order):
    all_splits = [tree_splits(tree) for tree in family]
    expected = set.intersection(*all_splits)

    def oracle(a, b, c, d):
        answers = {quartet_from_splits(s, (a, b, c, d)) for s in all_splits}
        return next(iter(answers)) if len(answers) == 1 else None

    rec = Reconstructor(oracle)
    result = rec.reconstruct(order)
    actual = tree_splits(result)
    assert actual == expected, (n, order, expected, actual)
    assert rec.contractions <= n - 3
    assert rec.calls <= 14 * n * n
    return rec.calls


def main():
    rng = random.Random(20261129)
    cases, maximum = 0, 0
    # All single trees and pairs through five taxa exercise exact topology,
    # contraction, unresolved stars, and variation in the insertion order.
    for n in range(4, 6):
        trees = list(binary_trees(n))
        families = [(t,) for t in trees]
        families.extend(combinations(trees, 2))
        for family in families:
            order = list(range(n))
            rng.shuffle(order)
            maximum = max(maximum, check_family(family, n, order))
            cases += 1
    # Larger complete tree lists provide controlled exact oracle families.
    for n in (6, 7):
        trees = list(binary_trees(n))
        for _ in range(40):
            family = rng.sample(trees, rng.randint(1, 5))
            order = list(range(n))
            rng.shuffle(order)
            maximum = max(maximum, check_family(family, n, order))
            cases += 1
    print(f"Verified {cases} exact-oracle families; largest query count {maximum}.")


if __name__ == "__main__":
    main()
