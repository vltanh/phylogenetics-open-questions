#!/usr/bin/env python3
"""Exact checks of admissible unions, structural bound, and the singleton regime."""

from fractions import Fraction
from itertools import combinations
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from towering_budget import PendantBudget, certified_singleton, single_prune_squared


def check_exhaustive_budgets():
    rng = Random(1173)
    for n in range(3, 10):
        labels = list(range(n))
        for _ in range(14):
            first = {i: Fraction(rng.randrange(0, 11), 3) for i in labels}
            second = {i: Fraction(rng.randrange(0, 11), 4) for i in labels}
            base = sum((first[i] - second[i])**2 for i in labels)
            slack = Fraction(rng.randrange(0, 30))
            budget = PendantBudget(first, second, base + slack)
            direct = {
                frozenset(group)
                for k in range(n + 1)
                for group in combinations(labels, k)
                if 4 * sum(first[i] * second[i] for i in group) <= slack
            }
            assert set(budget.feasible_unions()) == direct
            assert budget.cardinality() == max(map(len, direct))
            assert all(budget.prefix_possible(group) == (frozenset(group) in direct)
                       for k in range(n + 1) for group in combinations(labels, k))


def check_structural_filter():
    first = second = {"A": 10, "B": 10, "C": 10, "D": 10, "X": 1, "Y": 1}
    budget = PendantBudget(first, second, 9)
    def incompatible_quartet(keep):
        assert keep == {"A", "B", "C", "D"}
        return 9

    assert budget.prefix_possible({"X"})
    assert not budget.prefix_possible({"X"}, incompatible_quartet)
    assert budget.complete_possible({"X", "Y"})
    assert not budget.complete_possible({"X", "Y"}, incompatible_quartet)
    assert budget.cardinality() == 2


def check_singleton_geodesic():
    # Same five-tip orthant. The lifted central split lengths are swapped
    # (3/5, 4/5) -> (4/5, 3/5), and the cheap pendant is unchanged.
    first = second = {"A": 10, "B": 10, "C": 10, "D": 10, "X": Fraction(1, 20)}
    direct_squared = 2 * Fraction(1, 5)**2
    cheap = single_prune_squared(first["X"], second["X"], 0)
    # Each other singleton is necessarily much longer from pendants alone.
    scores = {"X": cheap}
    assert cheap == Fraction(1, 100) < direct_squared
    assert certified_singleton(first, second, direct_squared, scores) == cheap

    # Two or more cheap distinct leaves defeat the singleton certificate.
    lots = dict.fromkeys(first, Fraction(1, 100))
    assert certified_singleton(lots, lots, 1, dict.fromkeys(lots, 1)) is None


if __name__ == "__main__":
    check_exhaustive_budgets()
    check_structural_filter()
    check_singleton_geodesic()
    print("PASS: 98 exhaustive rational union budgets, retained-quartet pruning, and strict singleton shortcut")
