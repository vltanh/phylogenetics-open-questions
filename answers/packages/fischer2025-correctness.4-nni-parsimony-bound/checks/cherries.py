#!/usr/bin/env python3
"""Recover cherries from an explicit complete binary cumulative alignment.

Input: one binary character per line, all characters of score at most k on
the generating tree, exactly once each, including both complements.
The theorem guarantees exact recovery when k>=1 and n>=2k+3.
"""
from itertools import combinations
from math import comb
from pathlib import Path
import argparse
import json


def recover_cherries(alignment, k):
    if not alignment:
        raise ValueError('The alignment must be nonempty.')
    n = len(alignment[0])
    if k < 1 or n < 2*k+3:
        raise ValueError('The proven recognition regime requires k>=1 and n>=2k+3.')
    if any(len(f) != n or set(f) - {'0', '1'} for f in alignment):
        raise ValueError('Every line must be a binary character of the same length.')
    if len(set(alignment)) != len(alignment):
        raise ValueError('The complete alignment contains each character exactly once.')
    pairs = tuple(combinations(range(n), 2))
    values = {pair: 0 for pair in pairs}
    for f in alignment:
        for a, b in pairs:
            values[a, b] += 1 if f[a] == f[b] else -1
    ceiling = 2**(k+1) * comb(n-2-k, k)
    return {'leaves': n, 'score_cutoff': k, 'characters': len(alignment),
            'cherry_correlation': ceiling,
            'cherries': [[a+1, b+1] for (a,b), c in values.items() if c == ceiling],
            'pair_correlations': [dict(leaves=[a+1,b+1],correlation=c)
                                  for (a,b), c in values.items()]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('alignment', type=Path)
    parser.add_argument('--score', required=True, type=int, dest='k')
    args = parser.parse_args()
    alignment = [line.strip() for line in args.alignment.read_text().splitlines()
                 if line.strip()]
    try:
        result = recover_cherries(alignment, args.k)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
