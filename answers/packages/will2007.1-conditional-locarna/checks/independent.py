"""Replay selection on abstract symbols with a direct WPGMA weight oracle."""

from bisect import bisect_left
from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations, product
import json

from verify import clipped, replay, score_matrix, type_class, wpgma


def explicit_type_classes():
    """Enumerate profiles before conditioning, without following transition trails."""
    alphabet = (0, 1, 2)
    tested = 0
    for length in range(1, 6):
        buckets = defaultdict(set)
        for word in product(alphabet, repeat=length):
            transitions = tuple(sum(
                x == a and y == b for x, y in zip(word, word[1:])
            ) for a, b in product(alphabet, repeat=2))
            buckets[word[0], transitions].add(word)
        for (initial, transitions), words in buckets.items():
            expected = [
                int(initial == symbol) + sum(transitions[row * 3 + symbol] for row in alphabet)
                for symbol in alphabet
            ]
            for word in words:
                assert [word.count(symbol) for symbol in alphabet] == expected
                assert set(type_class(word)) == words
                assert len(type_class(word)) == len(words)
                tested += 1
    return tested


def weight_hierarchy(distance, vertices):
    """Find cluster distances directly from leaf weights on the merge tree."""
    weights = {(leaf,): {leaf: Fraction(1)} for leaf in vertices}
    merges = []
    while len(weights) > 1:
        best = min(
            (
                sum(
                    distance[tuple(sorted((i, j)))] * wi * wj
                    for i, wi in weights[left].items() for j, wj in weights[right].items()
                ),
                left,
                right,
            )
            for left, right in combinations(sorted(weights), 2)
        )
        height, left, right = best
        merged = tuple(sorted(left + right))
        weights[merged] = {
            i: weight / 2 for original in (weights.pop(left), weights.pop(right))
            for i, weight in original.items()
        }
        merges.append((merged, height))
    return merges


def exact_calibration():
    base = ((0, 0, 1, 0), (1, 1, 0, 1), (0, 1, 0, 0), (1, 0, 1, 1), (2,))
    leaves = tuple(range(len(base)))
    scores = [score_matrix(row) for row in product(*(type_class(word) for word in base))]
    batch_size = 3
    false_calls = {"rank": [0] * batch_size, "clipped": [0] * batch_size}
    distinct = {"rank": set(), "clipped": set()}
    for batch in product(scores, repeat=batch_size):
        sorted_columns = {edge: sorted(row[edge] for row in batch) for edge in batch[0]}
        ranked = [
            {
                edge: Fraction(batch_size - bisect_left(sorted_columns[edge], score), batch_size)
                for edge, score in row.items()
            }
            for row in batch
        ]
        by_cut = [clipped(row, 10) for row in batch]
        for name, distances in (("rank", ranked), ("clipped", by_cut)):
            hierarchies = [weight_hierarchy(row, leaves) for row in distances]
            assert hierarchies == [wpgma(row) for row in distances]
            distinct[name].update(tuple(group for group, _ in tree) for tree in hierarchies)
            candidates = [{group: -height for group, height in tree if 3 <= len(group) < len(leaves)}
                          for tree in hierarchies]
            maxima = [max(row.values()) for row in candidates]
            corrected = min(sum(m >= value for m in maxima) for value in candidates[0].values())
            for threshold in range(1, batch_size + 1):
                false_calls[name][threshold - 1] += corrected <= threshold
        expected = [
            {group: -height for group, height in weight_hierarchy(row, leaves) if len(group) >= 3}
            for row in ranked
        ]
        maxima = [max(row.values()) for row in expected]
        assert replay(batch) == [
            {
                group: Fraction(sum(m >= value for m in maxima), batch_size)
                for group, value in candidates.items()
            }
            for candidates in expected
        ]
    denominator = len(scores) ** batch_size
    assert all(len(trees) > 1 for trees in distinct.values())
    for totals in false_calls.values():
        assert all(Fraction(observed, denominator) <= Fraction(k, batch_size)
                   for k, observed in enumerate(totals, 1))
    assert replay([score_matrix(base[:2])] * batch_size) == [{}, {}, {}]
    return {key: [str(Fraction(num, denominator)) for num in totals]
            for key, totals in false_calls.items()}


def retained_arc_check():
    with localcontext() as ctx:
        ctx.prec = 60
        c = Decimal("0.08")
        p, other = Decimal("0.2"), Decimal("0.7")
        z, changed = Decimal("0.5"), Decimal("0.75")
        weight = lambda value, background: 1 + background * value.ln()
        actual = abs(weight(p, z) - weight(other, changed))
        bound = abs(c.ln()) * abs(z - changed) + max(z, changed) * abs(p - other) / c
        assert actual <= bound
        p0 = Decimal("0.01")
        cutoff = Decimal("0.05")
        inv = 1 / (1 / p0).ln()
        assert weight(cutoff, inv) + weight(Decimal("0.4"), inv) > 0
        assert weight(p, 1 / Decimal("40").ln()) < weight(p, 1 / Decimal("80").ln())


if __name__ == "__main__":
    retained_arc_check()
    print(json.dumps({
        "words_cross_checked_against_direct_profiles": explicit_type_classes(),
        "whole_hierarchy_rejection_rates": exact_calibration(),
        "cutoff_jump_and_background_direction": True,
    }, indent=2))
