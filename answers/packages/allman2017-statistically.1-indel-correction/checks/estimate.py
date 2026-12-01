#!/usr/bin/env python3
"""Stream replicated observed ancestor/descendant pairs and report moment estimates.

Usage: python checks/estimate.py pairs.tsv
The TSV must have columns ancestor and descendant. All ancestors must have the
same length >=2. DNA letters A/C map to +1 and G/T to -1. The channel assumptions
and independent replicated-locus regime are described in README.md.
"""
import csv
from fractions import Fraction as Q
import json
import sys
from verify import count_contrast, recover


def signs(s):
    s = s.upper()
    if any(c not in 'ACGT' for c in s):
        raise ValueError('Only unambiguous DNA letters A, C, G, T are supported.')
    return tuple(1 if c in 'AC' else -1 for c in s)


def estimate(path):
    count = total1 = total2 = total_length = 0
    m = None
    with open(path, newline='') as f:
        for row in csv.DictReader(f, delimiter='\t'):
            x, y = signs(row['ancestor']), signs(row['descendant'])
            if m is None:
                m = len(x)
            if len(x) != m or m < 2:
                raise ValueError('Each observed ancestor must have the same length >= 2.')
            count += 1
            total1 += count_contrast(x, 1) * count_contrast(y, 1)
            total2 += count_contrast(x, 2) * count_contrast(y, 2)
            total_length += len(y)
    if not count:
        raise ValueError('At least one pair is required.')
    a, b, r = Q(total1, count*m), Q(total2, count*(m-1)), Q(total_length, count*m)
    result = dict(replicates=count, ancestral_length=m,
                  moments={name: str(value) for name, value in zip(('a', 'b', 'r'), (a,b,r))})
    try:
        p, rho, u = recover(a, b, r)
    except ValueError as error:
        result.update(feasible=False, reason=str(error))
    else:
        result.update(feasible=True,
                      parameters={name: float(value) for name, value in
                                  zip(('survival', 'substitution_correlation', 'insertion'), (p,rho,u))})
    return result


if __name__ == '__main__':
    print(json.dumps(estimate(sys.argv[1]), indent=2))
