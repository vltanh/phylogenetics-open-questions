#!/usr/bin/env python3
"""Exact random-tree decisiveness for sunflower taxon coverage.

Usage: python checks/calculate.py --core 8 --petals 2 3 1 4
No third-party dependencies. The polynomial numerator/denominator computation
uses O(N min(E,N)) integer arithmetic operations after empty petals are dropped,
E=2*core-3, N=sum(petals). The additional Fraction normalization has its own cost.
"""
from fractions import Fraction
from math import prod
import argparse
import json


def occupancy_coefficients(m, cap):
    a = [1] + [0] * min(m, cap)
    for t in range(m):
        b = [0] * len(a)
        for j in range(1, min(t + 1, cap) + 1):
            b[j] = (2 * t + j) * a[j] + a[j - 1]
        a = b
    return a


def convolution(a, b, cap):
    out = [0] * (min(cap, len(a) + len(b) - 2) + 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b[:max(0, len(out) - i)]):
            out[i + j] += x * y
    return out


def exact(core, petals):
    if not petals:
        raise ValueError("provide at least one locus (a zero petal is allowed)")
    if core < 3 or any(m < 0 for m in petals):
        raise ValueError('core must be at least 3 and petal sizes nonnegative')
    e, n = 2 * core - 3, sum(petals)
    cap = min(e, n)
    coeff = [1]
    for m in petals:
        if m == 0:
            continue
        coeff = convolution(coeff, occupancy_coefficients(m, cap), cap)
    numerator, falling = 0, 1
    for b, c in enumerate(coeff):
        if b:
            falling *= e - b + 1
        numerator += falling * c
    denominator = prod(e + 2 * s for s in range(n))
    p = Fraction(numerator, denominator)
    return {'core': core, 'petals': list(petals), 'base_edges': e,
            'private_taxa': n, 'numerator': numerator, 'denominator': denominator,
            'probability': p}



if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--core', required=True, type=int)
    ap.add_argument('--petals', nargs='*', required=True, type=int)
    args = ap.parse_args()
    result = exact(args.core, args.petals)
    print(json.dumps({k: str(v) if isinstance(v, Fraction) else v
                      for k, v in result.items()}, indent=2))
