#!/usr/bin/env python3
"""Independent exact finite audits; not a substitute for the all-tree proof."""

from collections import Counter
from itertools import product
from math import comb
from random import Random

from k2p import (
    PAIRS, count, fibre_size, image, joins, label, leaves, local, number,
    one_lift, rank, raw_labelings, root_counts, star_endpoints, top,
    tree_shapes, unrank,
)


def main():
    checked = Counter()
    for m in range(1, 8):
        for tree in tree_shapes(m):
            fibres = Counter(image(tree, u)[1] for u in product(range(4), repeat=m))
            checked["leaf-group inputs"] += 4 ** m
            checked["tree shapes"] += 1
            assert len(fibres) == count(tree) == number(m + 1)
            assert root_counts(tree)[0] == root_counts(tree)[1]
            for x, f in fibres.items():
                assert local(tree, x)
                assert f == fibre_size(tree, x)
                assert star_endpoints(tree, x) == 2 * joins(tree, x) + int(top(tree, x) == 2)
                i = rank(tree, x)
                assert unrank(tree, i) == x
                for g in range(4):
                    if label(g) == top(tree, x):
                        u = one_lift(tree, x, g)
                        assert image(tree, u) == (g, x)
                        checked["prescribed-stem lifts"] += 1
                checked["fibres and rank inverses"] += 1
            assert {rank(tree, x) for x in fibres} == set(range(len(fibres)))
            if m <= 5:
                brute_local = {x for x in raw_labelings(tree) if local(tree, x)}
                assert brute_local == set(fibres)
                checked["all raw edge assignments"] += 3 ** (2 * m - 1)

    # Enumerate all free choices, independently compare with the actual fibre.
    for m in range(1, 6):
        for tree in tree_shapes(m):
            actual = {}
            for u in product(range(4), repeat=m):
                actual.setdefault(image(tree, u)[1], set()).add(u)
            for x, fibre in actual.items():
                generated = {
                    one_lift(tree, x, g, bits)
                    for g in range(4) if label(g) == top(tree, x)
                    for bits in product(range(2), repeat=joins(tree, x))
                }
                assert generated == fibre
                assert len(generated) == fibre_size(tree, x)
                checked["complete fibre parametrizations"] += 1

    # An integer binomial expansion evaluates the closed radical formula exactly.
    for n in range(1, 201):
        exact_closed = sum(comb(n, 2 * j) * 2 ** (n - j - 1)
                           for j in range(n // 2 + 1))
        assert exact_closed == number(n)
        checked["closed-form identities"] += 1

    rng = Random(20261129)

    def random_tree(m):
        if m == 1:
            return None
        k = rng.randrange(1, m)
        return random_tree(k), random_tree(m - k)

    for _ in range(1000):
        m = rng.randrange(1, 101)
        tree = random_tree(m)
        assert count(tree) == number(m + 1)
        i = rng.randrange(count(tree))
        x = unrank(tree, i)
        assert local(tree, x) and rank(tree, x) == i
        u = one_lift(tree, x)
        assert image(tree, u)[1] == x
        checked["large-tree exact round trips"] += 1

    for a in PAIRS:
        assert len(set(PAIRS[a])) == len(PAIRS[a])
        for g in range(4):
            if label(g) != a:
                continue
            for b, c in PAIRS[a]:
                lift_pairs = [(u, v) for u, v in product(range(4), repeat=2)
                              if label(u) == b and label(v) == c and u ^ v == g]
                assert len(lift_pairs) == (2 if b == c == 2 else 1)
                checked["local extension counts"] += 1

    print("PASS: all checks use exact integers and exhaustive finite inputs where indicated.")
    print("Scope: all unordered rooted shapes through 7 ordinary leaves for group inputs; through 5 for raw-edge enumeration and full fibre parametrization.")
    for key, value in checked.items():
        print(f"{key}: {value:,}")
    print("Counts for unrooted n=2,...,12:", [number(n) for n in range(2, 13)])


if __name__ == "__main__":
    main()
