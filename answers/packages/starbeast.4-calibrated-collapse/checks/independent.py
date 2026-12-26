#!/usr/bin/env python3
"""Check the collapse prior using pair mergers and a finite joint state law."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, prod

from verify import partition_mass


def levels_by_merging(n):
    """Advance a law by one uniformly chosen pair of blocks at each step."""
    singletons = frozenset(frozenset((i,)) for i in range(n))
    level = {singletons: Fraction(1)}
    for size in range(n, 0, -1):
        yield size, level
        if size == 1:
            break
        next_level = defaultdict(Fraction)
        for partition, probability in level.items():
            for first, second in combinations(partition, 2):
                merged = partition - {first, second} | {first | second}
                next_level[merged] += probability / comb(size, 2)
        level = next_level


def check_partition_law():
    for n in range(1, 8):
        for k, level in levels_by_merging(n):
            assert sum(level.values()) == 1
            for partition, probability in level.items():
                sizes = tuple(map(len, partition))
                labelled = Fraction(
                    factorial(k) * prod(map(factorial, sizes)),
                    factorial(n) * comb(n - 1, k - 1),
                )
                assert probability == labelled
                for q in (Fraction(1, 997), Fraction(1, 3), Fraction(996, 997)):
                    count_mass = comb(n - 1, k - 1) * q ** (n - k) * (1 - q) ** (k - 1)
                    assert probability * count_mass == partition_mass(sizes, q)

    assert partition_mass((1,), Fraction(6, 11)) == 1
    assert partition_mass((2, 1), Fraction(1)) == 0


def check_calibration():
    hyperprior = (Fraction(1, 3), Fraction(2, 3))
    level_pairs = list(levels_by_merging(3))
    partitions = [partition for _, level in level_pairs for partition in level]
    together_01 = frozenset((frozenset((0, 1)), frozenset((2,))))
    together_02 = frozenset((frozenset((0, 2)), frozenset((1,))))
    target = {together_01: Fraction(3, 5), together_02: Fraction(2, 5)}

    # The threshold mass includes the ordinary component below the cutoff.
    mixture_weights = (Fraction(1, 5), Fraction(2, 7))
    ordinary_masses = (Fraction(1, 6), Fraction(3, 5))
    joint = {}
    for theta, (omega, below) in enumerate(zip(mixture_weights, ordinary_masses, strict=True)):
        q = omega + (1 - omega) * below
        for partition in partitions:
            baseline = partition_mass(tuple(map(len, partition)), q)
            extra_state = Fraction(theta + len(partition), 7)
            conditional = (extra_state, 1 - extra_state)
            for state, state_mass in enumerate(conditional):
                base = baseline * state_mass
                joint[theta, partition, state] = (
                    hyperprior[theta] * base * target.get(partition, 0) / baseline
                )
            fibre = sum(joint[theta, partition, state] for state in range(2))
            assert fibre == hyperprior[theta] * target.get(partition, 0)
            if fibre:
                assert tuple(joint[theta, partition, state] / fibre for state in range(2)) == conditional

    assert sum(joint.values()) == 1
    for theta, prior_mass in enumerate(hyperprior):
        assert sum(mass for (t, _, _), mass in joint.items() if t == theta) == prior_mass

    def likelihood(partition, state):
        return Fraction(2 + state, 10) if partition == together_01 else Fraction(1, 10)

    weighted = {key: mass * likelihood(key[1], key[2]) for key, mass in joint.items()}
    evidence = sum(weighted.values())
    posterior = {key: weight / evidence for key, weight in weighted.items()}
    assert sum(posterior.values()) == 1
    assert sum(mass for (_, p, _), mass in posterior.items() if p == together_01) > target[together_01]


if __name__ == "__main__":
    check_partition_law()
    check_calibration()
    print("Pair-merger partition probabilities and exact joint-state calibration passed.")
