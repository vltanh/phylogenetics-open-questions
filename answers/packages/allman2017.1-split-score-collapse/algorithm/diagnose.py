#!/usr/bin/env python3
"""Exact collision certificate for flattening split scores; no tree is required.

Input JSON: {"patterns": ["ACGT...", ...], "weights": [optional exact numbers],
"minimum_side_size": b, "rank": 4}.  Patterns are alignment columns, indexed by
taxa. Duplicate columns are combined. Nonnegative weights may be integers,
decimal strings or rational strings such as "3/7". Output fractions are exact.
"""
from argparse import ArgumentParser
from collections import defaultdict
from decimal import Decimal
from fractions import Fraction
from itertools import combinations
from math import comb, sqrt
import json
from pathlib import Path


def canonical_patterns(patterns, weights=None):
    if not patterns:
        raise ValueError('At least one positive-weight pattern is required.')
    if any(not isinstance(p, str) for p in patterns):
        raise ValueError('Patterns must be strings.')
    n = len(patterns[0])
    if n < 2 or any(len(p) != n for p in patterns):
        raise ValueError('Patterns must have the same length, at least two taxa.')
    if weights is None:
        weights = [1] * len(patterns)
    if len(weights) != len(patterns):
        raise ValueError('Weights and patterns have different lengths.')
    table = defaultdict(Fraction)
    for p, raw in zip(patterns, weights):
        w = Fraction(str(raw))
        if w < 0:
            raise ValueError('Weights must be nonnegative.')
        table[p] += w
    items = sorted((p, w) for p, w in table.items() if w > 0)
    if not items:
        raise ValueError('All weights are zero.')
    return n, items


def diagnose(patterns, weights=None, minimum_side_size=None, rank=4):
    n, items = canonical_patterns(patterns, weights)
    side_size = n // 2 if minimum_side_size is None else Fraction(str(minimum_side_size))
    threshold = Fraction(str(rank))
    if side_size.denominator != 1 or threshold.denominator != 1:
        raise ValueError('minimum_side_size and rank must be integers.')
    b, rank = int(side_size), int(threshold)
    if not 1 <= b <= n // 2:
        raise ValueError('minimum_side_size must lie between 1 and floor(taxa/2).')
    if rank < 0:
        raise ValueError('rank must be nonnegative.')
    largest = -1
    witness = None
    for (i, (p, _)), (j, (q, _)) in combinations(enumerate(items), 2):
        a = sum(x == y for x, y in zip(p, q))
        if a > largest:
            largest, witness = a, [i, j]
    certified = largest < b
    sq = sorted((w * w for _, w in items), reverse=True)
    common = 1 - sum(sq[:rank], Fraction()) / sum(sq, Fraction())
    count = sum(comb(n, j) for j in range(b, n - b + 1)) // 2
    return {
        'taxa': n,
        'input_patterns': len(patterns),
        'distinct_positive_weight_patterns': len(items),
        'minimum_side_size': b,
        'rank_threshold': rank,
        'maximum_pair_agreement': None if largest < 0 else largest,
        'maximum_agreement_witness_indices': witness,
        'eligible_unordered_splits': count,
        'certified_identical_scores': certified,
        'common_squared_score': str(common) if certified else None,
        'common_score_decimal': sqrt(float(common)) if certified else None,
        'bootstrap_tie_persists': certified,
        'interpretation': (
            'Every split with both sides at least b taxa has this exact squared score; '
            'all reweightings preserve equality across those splits.' if certified else
            'The collision certificate fails. This does not establish that any scores differ.'
        ),
        'canonical_pattern_order': [p for p, _ in items],
        'canonical_weights': [str(w) for _, w in items],
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text(), parse_float=Decimal)
    result = diagnose(data['patterns'], data.get('weights'),
                      data.get('minimum_side_size'), data.get('rank', 4))
    rendered = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(rendered)
    else:
        print(rendered, end='')


if __name__ == '__main__':
    main()
