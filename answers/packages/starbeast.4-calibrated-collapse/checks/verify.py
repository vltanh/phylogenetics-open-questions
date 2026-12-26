#!/usr/bin/env python3
"""Check the finite collapse-partition formulas with exact rational arithmetic."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import factorial, lgamma, log, log1p, prod
from random import Random


def partition_from_gaps(order, cuts):
    """Return the unordered partition represented by an ordered tip list."""
    blocks = [{order[0]}]
    for item, cut in zip(order[1:], cuts, strict=True):
        if cut:
            blocks.append(set())
        blocks[-1].add(item)
    return frozenset(map(frozenset, blocks))


def partition_mass(sizes, q):
    """Compute the mass of one specified partition with these block sizes."""
    n, k = sum(sizes), len(sizes)
    numerator = factorial(k) * prod(map(factorial, sizes))
    return Fraction(numerator, factorial(n)) * q ** (n - k) * (1 - q) ** (k - 1)


def log_correction(sizes, q, log_target_mass):
    """Add this term to the log density for the baseline tree prior."""
    n, k = sum(sizes), len(sizes)
    log_factorials = sum(lgamma(size + 1) for size in sizes)
    log_baseline = (
        lgamma(k + 1) + log_factorials - lgamma(n + 1)
        + (n - k) * log(q) + (k - 1) * log1p(-q)
    )
    return log_target_mass - log_baseline


def conditional_gap_sample(blocks, sample_below, sample_above, rng):
    """Sample an ordered tree conditional on a prescribed partition."""
    block_order = sorted(map(sorted, blocks))
    rng.shuffle(block_order)
    order, heights = [], []
    for block in block_order:
        if order:
            heights.append(sample_above())
        rng.shuffle(block)
        order.append(block[0])
        for item in block[1:]:
            heights.append(sample_below())
            order.append(item)
    return order, heights


def enumerate_gap_cases(n):
    """Independently count all permutation and gap-cut outcomes."""
    counts = Counter()
    for order in permutations(range(n)):
        for cuts in product((False, True), repeat=n - 1):
            partition = partition_from_gaps(order, cuts)
            counts[partition, sum(cuts)] += 1
    return counts


def verify():
    total_cases = 0
    for n in range(1, 7):
        counts = enumerate_gap_cases(n)
        total_cases += sum(counts.values())
        for q in (Fraction(1, 5), Fraction(1, 2), Fraction(8, 9)):
            enumerated_mass = {}
            for (partition, cut_count), multiplicity in counts.items():
                assert cut_count == len(partition) - 1
                sizes = tuple(map(len, partition))
                exact = (
                    Fraction(multiplicity, factorial(n))
                    * q ** (n - 1 - cut_count) * (1 - q) ** cut_count
                )
                assert exact == partition_mass(sizes, q)
                enumerated_mass[partition] = exact
            assert sum(enumerated_mass.values()) == 1

            # Use a nonuniform target with zeros to check actual relabelings.
            targets = {
                partition: len(partition) - 1 if n > 1 else 1
                for partition in enumerated_mass
            }
            normalization = sum(targets.values())
            exact_tilt = {
                partition: base * Fraction(targets[partition], normalization) / base
                for partition, base in enumerated_mass.items()
            }
            assert sum(exact_tilt.values()) == 1
            for partition, weight in exact_tilt.items():
                assert weight == Fraction(targets[partition], normalization)
                if weight:
                    lengths = tuple(map(len, partition))
                    expected = log(float(weight / enumerated_mass[partition]))
                    calculated = log_correction(lengths, float(q), log(float(weight)))
                    assert abs(calculated - expected) < 1e-12

    rng = Random(579)
    for blocks, _ in enumerate_gap_cases(4):
        for _ in range(10):
            order, heights = conditional_gap_sample(blocks, lambda: 0.1, lambda: 0.3, rng)
            assert partition_from_gaps(order, [h > 0.2 for h in heights]) == blocks

    # Two distinct hyperparameter values produce exactly the chosen joint rectangles.
    counts = enumerate_gap_cases(3)
    hyperprior = {Fraction(1, 4): Fraction(1, 3), Fraction(5, 8): Fraction(2, 3)}
    target = {
        frozenset({frozenset({0, 1}), frozenset({2})}): Fraction(3, 5),
        frozenset({frozenset({0, 2}), frozenset({1})}): Fraction(2, 5),
    }
    joint = {}
    for q, hypermass in hyperprior.items():
        for (partition, cuts), multiplicity in counts.items():
            proposed = Fraction(multiplicity, factorial(3)) * q ** (2 - cuts) * (1 - q) ** cuts
            correct = target.get(partition, 0) / partition_mass(tuple(map(len, partition)), q)
            joint[q, partition] = hypermass * proposed * correct
        assert sum(weight for (key, _), weight in joint.items() if key == q) == hypermass
    assert sum(joint[q, p] for q in hyperprior for p in target if any({0,1} <= b for b in p)) == Fraction(3, 5)
    print(f"Verified {total_cases} permutation/cut cases, three gap probabilities and exact prior replacement.")


if __name__ == "__main__":
    verify()
