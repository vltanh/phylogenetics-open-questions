#!/usr/bin/env python3
"""Exact quartet diagnostic for the three candidate star-underfitting inequalities."""
from fractions import Fraction as F
import argparse
import json

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('weights', nargs=4, type=F, help='positive taxon weights, e.g. 1 4 4 16')
a = p.parse_args()
if min(a.weights) <= 0:
    p.error('Every weight must be strictly positive.')
w, x, y, z = a.weights
A, B, C = w*x+y*z, w*y+x*z, w*z+x*y
den = A*B+A*C+B*C
coef = [B*C/den, A*C/den, A*B/den]
names = ['01|23', '02|13', '03|12']
print(json.dumps({'weights': list(map(str, a.weights)),
    'star_safe_for_every_positive_quartet': max(coef) <= F(1,2),
    'splits': {name: {'opposite_pair_coefficient': str(q),
                      'internal_edge_multiplier': str(2*(1-q)),
                      'strict_undercut': q > F(1,2)}
               for name,q in zip(names,coef)},
    'scope': 'Fixed positive object weights; unconstrained WLS on four taxa; not a topology-recovery guarantee.'}, indent=2))
