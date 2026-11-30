#!/usr/bin/env python3
"""Print the exact finite-n lower probability certificate; no estimated probabilities."""
import argparse
from fractions import Fraction
from verify import failure_bound

p=argparse.ArgumentParser()
p.add_argument('n',type=int)
a=p.parse_args()
if a.n < 4:
    p.error('n must be at least 4')
k=min(range(2,a.n//2+1),key=lambda k:failure_bound(a.n,k))
b=failure_bound(a.n,k)
lo=max(Fraction(0),1-b)
print(f'n={a.n}; k={k}')
print(f'noncone upper certificate: min(1, {b})')
print(f'cone lower certificate: {lo} ({float(lo):.12g})')
