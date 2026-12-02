#!/usr/bin/env python3
"""Compare the count generator and likelihood to independent finite checks."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import exp

from paired_markers import Branch, Rates, TYPES, counts, likelihood, root_values, transition_rates


def labelled_transitions(lineages, rates):
    """Iterate distinct chromosome identities before taking the count projection."""
    moves = Counter()
    for i, lineage in enumerate(lineages):
        before = list(lineages[:i] + lineages[i + 1:])
        a, b = lineage
        if a is not None:
            moves[counts(before + [(1 - a, b)])] += rates.mutation_a
        if b is not None:
            moves[counts(before + [(a, 1 - b)])] += rates.mutation_b
        if a is not None and b is not None:
            moves[counts(before + [(a, None), (None, b)])] += rates.recombination
    for i, j in combinations(range(len(lineages)), 2):
        keep = [x for k, x in enumerate(lineages) if k not in (i, j)]
        pairs = tuple({x, y} - {None} for x, y in zip(lineages[i], lineages[j]))
        if any(len(pair) > 1 for pair in pairs):
            moves[None] += rates.coalescence
        else:
            merged = tuple(next(iter(pair)) if pair else None for pair in pairs)
            moves[counts(keep + [merged])] += rates.coalescence
    return moves


def main():
    positive = Rates(F(3), F(7, 5), F(1, 4), F(5, 7))
    zero_recomb = positive._replace(recombination=F(0))
    for n in range(5):
        for states in product(TYPES, repeat=n):
            assert transition_rates(counts(states), positive) == labelled_transitions(states, positive)

    complete = TYPES[4:]
    states = {counts((x, y)) for x, y in product(complete, repeat=2)}
    for rates in (positive, zero_recomb):
        masses = root_values(states, rates, (True, True))
        joint = {(x, y): masses[counts((x, y))] for x, y in product(complete, repeat=2)}
        assert sum(joint.values()) == 1
        c, _, ua, ub = rates
        both_equal = sum(p for (x, y), p in joint.items() if x == y)
        same_a = sum(p for (x, y), p in joint.items() if x[0] == y[0])
        same_b = sum(p for (x, y), p in joint.items() if x[1] == y[1])
        assert same_a == (1 + c / (c + 4 * ua)) / 2
        assert same_b == (1 + c / (c + 4 * ub)) / 2
        if not rates.recombination:
            covariance = (c / (c + 4 * ua + 4 * ub) - c ** 2 / ((c + 4 * ua) * (c + 4 * ub))) / 4
            assert both_equal - same_a * same_b == covariance > 0
        else:
            linked_both_equal = both_equal
    assert linked_both_equal != both_equal

    # Two finite populations, unequal durations, and a join into the root population.
    a, b = 0.2, 0.6
    joined = {
        (x, y): likelihood((Branch(a, positive, observed=(x,)), Branch(b, positive, observed=(y,))), positive)
        for x, y in product(complete, repeat=2)
    }
    assert abs(sum(joined.values()) - 1) < 1e-12
    same = sum(p for (x, y), p in joined.items() if x[0] == y[0])
    c, _, ua, _ = positive
    expected = (1 + exp(-2 * float(ua) * (a + b)) * float(c / (c + 4 * ua))) / 2
    assert abs(same - expected) < 1e-12
    for datum in ((0, 0), (0, 1)):
        n = likelihood((Branch(a, positive, observed=((datum[0], None),)),
                        Branch(b, positive, observed=((datum[1], None),))), positive)
        expanded = sum(p for (x, y), p in joined.items() if (x[0], y[0]) == datum)
        assert abs(n - expanded) < 1e-12

    print("Verified 4,681 labelled configurations, exact normalization and LD, and finite-branch pruning.")


if __name__ == "__main__":
    main()
