#!/usr/bin/env python3
"""Print the exact finite-n lower probability certificate; no estimated probabilities."""
import argparse
import sys
sys.dont_write_bytecode = True
from fractions import Fraction
from verify import failure_bound, cube_failure_bound

p=argparse.ArgumentParser()
p.add_argument('n',type=int)
p.add_argument('--balanced-only',action='store_true',help='Use only the general balanced-moment law')
a=p.parse_args()
if a.n < 4:
    p.error('n must be at least 4')
choices=[(failure_bound(a.n,k),k,'balanced moments') for k in range(2,a.n//2+1)]
if not a.balanced_only:
    choices += [(cube_failure_bound(a.n,k),k,'uniform cube second moments')
                for k in range(2,a.n//2+1) if a.n+4-4*k>0]
b,k,law=min(choices)
lo=max(Fraction(0),1-b)
print(f'n={a.n}; k={k}; law={law}')
print(f'noncone upper certificate: min(1, {b})')
print(f'cone lower certificate: {lo} ({float(lo):.12g})')
