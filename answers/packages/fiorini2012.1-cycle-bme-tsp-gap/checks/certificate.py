#!/usr/bin/env python3
"""Print exact finite-n lower/upper certificates, independent of tree search."""
from fractions import Fraction as Q
import argparse
p=argparse.ArgumentParser();p.add_argument('n',type=int);args=p.parse_args();n=args.n
if n<3:raise SystemExit('n must be at least 3')
values=[(2*n-6*h-8-Q(2*n,2**h)-(n%2),h) for h in range(n.bit_length()+5)]
lo,h=max(values)
# The classical TSP floor is sometimes stronger for small n.
lo=max(Q(n),lo)
print('taxa:',n)
print('dyadic cutoff:',h)
print('certified optimum interval:',lo,'<= OPT <=',2*(n-1))
print('certified OPT/TSP interval:',lo/n,'<= OPT/TSP <=',Q(2*(n-1),n))
