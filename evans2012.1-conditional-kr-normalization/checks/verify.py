#!/usr/bin/env python3
"""Independent finite checks; not a substitute for the proofs or Lean compilation."""

from fractions import Fraction
from itertools import product
from algorithm import Leaf, Edge, Fork, pooled_maximum, cut_description, score_from_cuts, all_scores, normalize


def shape_trees(capacities):
    if len(capacities) == 1:
        yield Leaf(capacities[0])
    else:
        for split in range(1, len(capacities)):
            for left in shape_trees(capacities[:split]):
                for right in shape_trees(capacities[split:]):
                    yield Fork(Edge(Fraction(split, 2), left),
                               Edge(Fraction(len(capacities) - split, 3), right))


def star(capacities):
    if len(capacities) == 1:
        return Edge(1, Leaf(capacities[0]))
    return Fork(Edge(1, Leaf(capacities[0])), star(capacities[1:]))


def binary_caterpillar(capacities, pendant):
    if len(capacities) == 2:
        return Fork(Edge(pendant, Leaf(capacities[0])), Edge(pendant, Leaf(capacities[1])))
    return Fork(Edge(pendant, Leaf(capacities[0])),
                Edge(1, binary_caterpillar(capacities[1:], pendant)))


def run():
    tree_cases = allocation_cases = 0
    for leaves in range(1, 5):
        for capacities in product(range(4), repeat=leaves):
            if sum(capacities) % 2:
                continue
            n = sum(capacities) // 2
            for tree in shape_trees(capacities):
                actual, witness, _ = pooled_maximum(tree, n)
                scored = all_scores(tree, n)
                assert actual == max(value for _, value in scored)
                c, cuts = cut_description(tree)
                assert sum(witness) == n
                assert score_from_cuts(c, cuts, witness) == actual
                assert all(value <= actual for _, value in scored)
                # Each edge can be independently reversed at balanced total.
                all_indices = set(range(len(c)))
                reversed_cuts = [(length, tuple(sorted(all_indices - set(side))))
                                 for length, side in cuts]
                for x, value in scored:
                    assert score_from_cuts(c, reversed_cuts, x) == value
                    assert score_from_cuts(c, cuts, [ci - xi for ci, xi in zip(c, x)]) == value
                empty_extension = Fork(tree, Edge(17, Leaf(0)))
                assert pooled_maximum(empty_extension, n)[0] == actual
                # Unary chains test exact edge subdivision, including rational lengths.
                once = Edge(Fraction(7, 6), tree)
                twice = Edge(Fraction(1, 2), Edge(Fraction(2, 3), tree))
                assert pooled_maximum(once, n)[0] == pooled_maximum(twice, n)[0]
                if n:
                    for x, value in scored:
                        report = normalize(tree, x)
                        assert 0 <= report["normalized_kr"] <= 1
                        if value == actual and actual:
                            assert report["normalized_kr"] == 1
                tree_cases += 1
                allocation_cases += len(scored)
    partition_cases = binary_cases = 0
    for leaves in range(1, 6):
        for original in product(range(1, 4), repeat=leaves):
            # Binary-encoded PARTITION reduction c_i=2*w_i, n=sum w_i.
            capacities = [2 * w for w in original]
            n = sum(original)
            best, _, _ = pooled_maximum(star(capacities), n)
            part = any(sum(c for c, bit in zip(capacities, bits) if bit) == n
                       for bits in product((False, True), repeat=leaves))
            assert best <= 2 * n
            assert (best == 2 * n) == part
            partition_cases += 1
            if leaves >= 3:
                bound = (leaves - 2) * (2 * n)
                pendant = bound + 1
                binary = binary_caterpillar(capacities, pendant)
                binary_best, _, _ = pooled_maximum(binary, n)
                assert (binary_best >= pendant * 2 * n) == part
                binary_cases += 1
    # Three equally populated tips: familiar median/diameter bounds are not sharp.
    three = star([2, 2, 2])
    report = normalize(three, [2, 0, 1])
    assert report["raw_kr"] == Fraction(4, 3)
    assert report["maximum_kr"] == Fraction(4, 3)
    assert report["normalized_kr"] == 1
    # Degenerate zero lengths use the declared 0/0=0 convention.
    zero = Fork(Leaf(2), Leaf(2))
    assert normalize(zero, [2, 0])["normalized_kr"] == 0
    print(f"PASS: {tree_cases} tree cases; {allocation_cases} feasible allocations; "
          f"{partition_cases} star and {binary_cases} positive-binary PARTITION reductions; "
          "exact Fraction arithmetic.")
    print("Lean source not compiled; numerical/enumerative checks do not certify Lean.")


if __name__ == "__main__":
    run()
