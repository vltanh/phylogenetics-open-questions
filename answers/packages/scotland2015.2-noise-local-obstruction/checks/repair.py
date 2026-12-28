#!/usr/bin/env python3
"""Reference local optimizer from observed columns; no signal/noise labels.

Input is JSON {"columns": ["01010101", ...]}. Consecutive four-taxon groups
must be the disjoint balanced pendant quartets of the supplied tree. The
backbone does not affect the score certificate. This Python program is a
reference implementation, not Lean-extracted code.
"""
import argparse
import json
import sys


def support(v):
    for q, (a, b, c, d) in enumerate(((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))):
        if v[a] == v[b] and v[c] == v[d] and v[a] != v[c]:
            return q
    return None


def optimize(columns):
    if not columns or not isinstance(columns, list) or not all(isinstance(x, str) for x in columns):
        raise ValueError('columns must be a nonempty list of binary strings')
    n = len(columns[0])
    if n == 0 or n % 4 or any(len(x) != n or set(x) - {'0', '1'} for x in columns):
        raise ValueError('equal column lengths must be positive multiples of four; states must be 0/1')
    counts = [[0, 0, 0] for _ in range(n // 4)]
    for column in columns:
        for i, votes in enumerate(counts):
            q = support(column[4*i:4*i+4])
            if q is not None:
                votes[q] += 1
    choices = []
    for a, b, c in counts:
        choices.append(0 if b <= a and c <= a else (1 if c <= b else 2))
    gain = sum(v[q] - v[0] for v, q in zip(counts, choices))
    assert gain >= 0
    return {'taxa': n, 'columns': len(columns), 'pairings': ['01|23', '02|13', '03|12'],
            'local_votes': counts, 'chosen_pairings': choices, 'score_improvement': gain,
            'scope': 'optimal over the balanced rearrangement family; global MP not computed'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', nargs='?', help='JSON path; otherwise read standard input')
    args = parser.parse_args()
    try:
        if args.input:
            with open(args.input) as f:
                data = json.load(f)
        else:
            data = json.load(sys.stdin)
        result = optimize(data['columns'])
    except (ValueError, KeyError, TypeError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
