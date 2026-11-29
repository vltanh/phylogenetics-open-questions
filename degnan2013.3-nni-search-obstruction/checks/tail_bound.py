#!/usr/bin/env python3
"""Exact upper bound on encountering the species tree in NNI neighborhoods.

Input survival x=exp(-t), y=exp(-3h) describes one balanced four-taxon block.
The result is a one-sided certificate, not the full NNI-distance distribution.
"""
from fractions import Fraction as F
import argparse
import json


def block(x, y):
    x, y = F(x), F(y)
    if not (0 <= x <= 1 and 0 <= y <= 1):
        raise ValueError('survival parameters must lie in [0,1]')
    q1 = F(2, 9) * x*x * (1-y)**2
    q2 = F(2, 3) * x*x * (1-y*y)
    return (1-q1-q2, q1, q2)


def coefficients(blocks, radius):
    """Truncated polynomial product: O(m min(radius+1,2m+1)) operations."""
    if radius < 0:
        return []
    out = [F(1)]
    for qs in blocks:
        nxt = [F(0)] * min(radius+1, len(out)+2)
        for i, p in enumerate(out):
            for j, q in enumerate(qs):
                if i+j < len(nxt):
                    nxt[i+j] += p*q
        out = nxt
    return out


def bound(blocks, radius, loci=1):
    blocks = tuple(blocks)
    if radius < 0 or loci < 0:
        raise ValueError('radius and loci must be nonnegative')
    cdf = sum(coefficients(blocks, radius), F(0))
    near = min(F(1), loci*cdf)
    return {
        'blocks': len(blocks), 'constructed_taxa': 4*len(blocks)+1,
        'radius': radius, 'loci': loci,
        'marker_cdf_exact': str(cdf),
        'any_locus_near_upper_bound': str(near),
        'any_locus_near_upper_bound_float': float(near),
        'every_locus_far_lower_bound': str(1-near),
        'interpretation': 'one-sided NNI-distance bound; no between-locus independence required',
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--blocks', type=int, required=True)
    parser.add_argument('--radius', type=int, required=True)
    parser.add_argument('--loci', type=int, default=1)
    parser.add_argument('--x', default='999/1000')
    parser.add_argument('--y', default='1/1000')
    args = parser.parse_args()
    if args.blocks < 1:
        parser.error('--blocks must be positive')
    print(json.dumps(bound([block(args.x, args.y)]*args.blocks,
                           args.radius, args.loci), indent=2))


if __name__ == '__main__':
    main()
