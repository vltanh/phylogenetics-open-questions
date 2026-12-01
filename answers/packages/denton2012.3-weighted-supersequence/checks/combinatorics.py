#!/usr/bin/env python3
"""Exact independent checks of concrete alignment/supersequence constructions.

This script does not execute Lean or substitute finite tests for its all-size
statements. It checks literal strings and exact rational probabilities.
"""

from fractions import Fraction
from itertools import product
import json
from math import prod


def words(maximum):
    return [w for length in range(maximum + 1)
            for w in product(range(2), repeat=length)]


def sublist(u, v):
    cursor = iter(v)
    return all(any(a == b for b in cursor) for a in u)


def row(alignment, i):
    return tuple(c[i] for c in alignment if c[i] is not None)


def expand(alignment):
    return tuple(a for c in alignment for a in sorted(set(c) - {None}))


def word_weight(word, pi):
    return prod((pi[a] for a in word), start=Fraction(1))


def zero_likelihood(alignment, pi):
    return prod((sum((pi[a] for a in range(2)
                      if all(x is None or x == a for x in c)), Fraction(0))
                 for c in alignment), start=Fraction(1))


def greedy(inputs, word):
    remaining = [list(x) for x in inputs]
    alignment = []
    for a in word:
        column = []
        for suffix in remaining:
            if suffix and suffix[0] == a:
                column.append(a)
                del suffix[0]
            else:
                column.append(None)
        alignment.append(tuple(column))
    return alignment


def main():
    pi = (Fraction(1, 3), Fraction(2, 3))
    columns = list(product((None, 0, 1), repeat=2))
    alignment_count = 0
    for length in range(5):
        for alignment in product(columns, repeat=length):
            expanded = expand(alignment)
            assert all(sublist(row(alignment, i), expanded) for i in range(2))
            assert len(expanded) <= sum(len(row(alignment, i)) for i in range(2))
            assert word_weight(expanded, pi) == prod(
                (word_weight(sorted(set(c) - {None}), pi) for c in alignment),
                start=Fraction(1))
            cleaned = [c for c in alignment if any(x is not None for x in c)]
            assert all(row(alignment, i) == row(cleaned, i) for i in range(2))
            assert zero_likelihood(alignment, pi) == zero_likelihood(cleaned, pi)
            alignment_count += 1

    witness_count = 0
    weight_regimes = [pi, (Fraction(2), Fraction(3)), (Fraction(0), Fraction(1))]
    for inputs in product(words(3), repeat=2):
        for word in words(5):
            if not all(sublist(x, word) for x in inputs):
                continue
            alignment = greedy(inputs, word)
            assert all(row(alignment, i) == inputs[i] for i in range(2))
            bounded = expand(alignment)
            assert all(sublist(x, bounded) for x in inputs)
            assert len(bounded) <= sum(map(len, inputs))
            for weights in weight_regimes:
                assert word_weight(word, weights) <= zero_likelihood(alignment, weights)
                if sum(weights) == 1:
                    assert word_weight(word, weights) <= word_weight(bounded, weights)
            witness_count += 1

    print(json.dumps({"status": "PASS", "lean_execution_by_this_check": False,
                      "alignment_expansions_and_gap_removals": alignment_count,
                      "greedy_common_word_witnesses": witness_count,
                      "letter_weight_regimes": len(weight_regimes)}, indent=2))


if __name__ == "__main__":
    main()
