#!/usr/bin/env python3
"""Audit the decoder with exhaustive column-rank assignments on synthetic rows."""

from fractions import Fraction
from itertools import combinations, product

from verify import certificate, decode, ordered_blocks, posterior


def residue_pairs(rows):
    return tuple((u, v) for left, right in combinations(rows, 2) for u in left for v in right)


def arrangements(rows):
    """Enumerate displays by assigning a column number to every residue at once."""
    labels = tuple(u for row in rows for u in row)
    for width in range(1, len(labels) + 1):
        for positions in product(range(width), repeat=len(labels)):
            if len(set(positions)) != width:
                continue
            rank = dict(zip(labels, positions, strict=True))
            if any(rank[u] >= rank[v] for row in rows for u, v in zip(row, row[1:])):
                continue
            yield tuple(tuple(u for u in labels if rank[u] == j) for j in range(width))


def displayed_pairs(display):
    return frozenset((u, v) if u < v else (v, u) for c in display for u, v in combinations(c, 2))


def evaluate(display, weights):
    return sum(weights.get(pair, 0) for pair in displayed_pairs(display))


def feasible_block_ranks(rows):
    labels = tuple(u for row in rows for u in row)
    for tags in product(range(len(labels)), repeat=len(labels)):
        rank = dict(zip(labels, tags, strict=True))
        if all(rank[u] <= rank[v] for row in rows for u, v in zip(row, row[1:])):
            yield rank


def verify_signed_tables(rows):
    pairs = residue_pairs(rows)
    displays = tuple(arrangements(rows))
    admissible_ranks = tuple(feasible_block_ranks(rows))
    for values in product((-1, 0, 1), repeat=len(pairs)):
        weights = dict(zip(pairs, values, strict=True))
        positives = [pair for pair, value in weights.items() if value > 0]
        ranks = [r for r in admissible_ranks if all(r[u] == r[v] for u, v in positives)]
        blocks = ordered_blocks(rows, weights)
        labels = tuple(u for row in rows for u in row)
        assert set().union(*blocks) == set(labels)
        tag = {u: i for i, block in enumerate(blocks) for u in block}
        assert all(tag[u] <= tag[v] for row in rows for u, v in zip(row, row[1:]))
        for u, v in combinations(labels, 2):
            assert (tag[u] == tag[v]) == all(r[u] == r[v] for r in ranks)

        expected = max(evaluate(a, weights) for a in displays)
        found = decode(rows, weights)
        canonical_display = tuple(tuple(sorted(col)) for col in found)
        assert canonical_display in displays
        assert evaluate(found, weights) == expected

        removed = {pair: weights[pair] for pair in positives[::2]}
        candidate, bound = certificate(rows, weights, removed)
        oracle_upper = sum(
            max(evaluate(a, removed) for a in arrangements((left, right)))
            for left, right in combinations(rows, 2)
        )
        assert bound == oracle_upper - evaluate(candidate, removed)
        assert 0 <= expected - evaluate(candidate, weights) <= bound


def verify_coherent_expected_gain(rows):
    displays = tuple(arrangements(rows))
    reference = displays[::3] + displays[:2]
    match, _, baseline, weights = posterior(rows, reference, Fraction(1, 2))
    slots = tuple((u, j) for i, row in enumerate(rows) for u in row
                  for j in range(len(rows)) if i != j)

    def column_partners(alignment):
        partners = dict.fromkeys(slots)
        for col in alignment:
            for u, v in combinations(col, 2):
                partners[u, v[0]] = v
                partners[v, u[0]] = u
        return partners

    truth = tuple(map(column_partners, reference))
    for display in displays:
        guess = column_partners(display)
        expected = Fraction(sum(d[slot] == guess[slot] for d in truth for slot in slots), 2 * len(truth))
        assert expected == baseline + evaluate(display, weights)

    previous_fp_min = None
    for penalty in map(Fraction, (0, 1, 2, 4)):
        def values(display):
            pairs = displayed_pairs(display)
            true = sum(match[p] for p in pairs)
            false = len(pairs) - true
            return true - penalty * false, false

        outcomes = tuple(map(values, displays))
        best = max(score for score, _ in outcomes)
        false_at_optimum = [fp for score, fp in outcomes if score == best]
        if previous_fp_min is not None:
            assert max(false_at_optimum) <= previous_fp_min
        previous_fp_min = min(false_at_optimum)


if __name__ == "__main__":
    rows = (((0, 0), (0, 1)), ((1, 0),), ((2, 0),))
    verify_signed_tables(rows)
    verify_coherent_expected_gain(rows + ((),))
    print("Independent ordered-block, omission, posterior-gain and penalty checks passed.")
