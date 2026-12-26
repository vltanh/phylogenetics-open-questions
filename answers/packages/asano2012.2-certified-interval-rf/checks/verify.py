#!/usr/bin/env python3
"""Independent finite checks; these supplement, and do not replace, Lean proofs."""
from collections import Counter
from itertools import combinations, permutations, product
from random import Random
from interval_rf import EncodedNetwork, certified_rf, certified_trial, rectangle_counts


def oracle(left, right):
    a, b = left.explicit(), right.explicit()
    return sum(abs(a[c] - b[c]) for c in a.keys() | b.keys())


def main():
    rectangle_instances = 0
    for n in range(1, 6):
        intervals = list(combinations(range(n + 1), 2))
        rectangles = [(a, b - 1, c, d - 1) for a, b in intervals for c, d in intervals]
        for permutation in permutations(range(n)):
            expected = [sum(a <= x <= b and c <= permutation[x] <= d for x in range(n))
                        for a, b, c, d in rectangles]
            assert rectangle_counts(permutation, rectangles) == expected
            rectangle_instances += len(rectangles)

    # Exhaust all weight assignments for two different 4-leaf orders, with duplicates.
    # Small moduli deliberately produce collisions, including the all-zero seed.
    left = EncodedNetwork.from_clusters((0, 1, 2, 3), [{0, 2}, {0, 2}, {0, 1, 3}, {3}])
    right = EncodedNetwork.from_clusters((2, 0, 3, 1), [{0, 2}, {0, 1, 3}, {3}, {3}])
    accepted = rejected = 0
    for modulus in (2, 3, 4, 5):
        for values in product(range(modulus), repeat=4):
            got, _ = certified_trial(left, right, dict(enumerate(values)), modulus)
            if got is None:
                rejected += 1
            else:
                assert got == oracle(left, right)
                accepted += 1
    assert accepted and rejected

    # Adversarial equal-size collision must be rejected by the rectangle check.
    a = EncodedNetwork.from_clusters((0, 1, 2, 3), [{0, 1}])
    b = EncodedNetwork.from_clusters((3, 2, 1, 0), [{2, 3}])
    assert certified_trial(a, b, dict.fromkeys(range(4), 0), 2)[0] is None
    # Repeated clusters and half-integer distances remain visible.
    a = EncodedNetwork.from_clusters((0, 1), [{0}, {0}, {0, 1}])
    b = EncodedNetwork.from_clusters((1, 0), [{0}, {0, 1}])
    assert certified_rf(a, b, seed=0)[0] == 1
    # Empty clusters and empty collections have their mathematical semantics.
    a = EncodedNetwork.from_clusters((), [[], []])
    b = EncodedNetwork.from_clusters((), [[]])
    assert certified_rf(a, b, seed=0)[0] == 1

    rng = Random(20261129)
    random_pairs = 0
    max_trials = 0
    for n in (1, 2, 3, 5, 10, 25, 60):
        for _ in range(20):
            order1, order2 = list(range(n)), list(range(n))
            rng.shuffle(order1)
            rng.shuffle(order2)
            pool = [set(x for x in range(n) if rng.randrange(2)) for _ in range(16)]
            c1 = [rng.choice(pool) for _ in range(rng.randrange(1, 60))]
            c2 = [rng.choice(pool) for _ in range(rng.randrange(1, 60))]
            a = EncodedNetwork.from_clusters(order1, c1)
            b = EncodedNetwork.from_clusters(order2, c2)
            got, stats = certified_rf(a, b, seed=rng.randrange(2**32), max_trials=50)
            assert got == oracle(a, b)
            max_trials = max(max_trials, stats['trials'])
            random_pairs += 1
    print(f'PASS: {rectangle_instances} exact rectangle counts; {accepted} accepted and '
          f'{rejected} rejected deliberately collision-heavy seeds; {random_pairs} '
          f'random multiset comparisons; max trials {max_trials}.')


if __name__ == '__main__':
    main()
