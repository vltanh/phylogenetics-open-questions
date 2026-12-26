#!/usr/bin/env python3
"""Independent exact checks for the fibre formula and conditional weights."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import factorial
import argparse

def summary(c):
    a,b,c2,d,e=c
    return sum(c), b+c2+e, b+d+e, c2+d+e

def fibre(c):
    a,b,c2,d,e=c
    lo=-min(a,e//2); hi=min(b,c2,d)
    return [(a+k,b-k,c2-k,d-k,e+2*k) for k in range(lo,hi+1)]

def tables(n):
    for a in range(n+1):
      for b in range(n-a+1):
       for c in range(n-a-b+1):
        for d in range(n-a-b-c+1):
          yield a,b,c,d,n-a-b-c-d

def coefficient(c):
    den=1
    for v in c: den*=factorial(v)
    return F(factorial(sum(c)),den)

def weight(c,p):
    z=coefficient(c)
    for count,prob in zip(c,p): z*=prob**count
    return z

def odds(p): return p[0]*p[4]**2/(p[1]*p[2]*p[3])

def star_profile(q,a):
    b=(1-a)/(q-1)
    p0=a**3+(q-1)*b**3
    p1=a*a+(q-1)*b*b-p0
    return p0,p1,p1,p1,1-p0-3*p1

def check(max_n):
    checked=0
    for n in range(max_n+1):
        buckets=defaultdict(list)
        for c in tables(n): buckets[summary(c)].append(c)
        assert max(map(len,buckets.values()))==n//3+1
        for group in buckets.values():
            expected=set(group)
            for c in group:
                assert set(fibre(c))==expected
                assert len(fibre(c))==min(c[1:4])+min(c[0],c[4]//2)+1
                checked+=1
    p=star_profile(4,F(1,2)); q=star_profile(4,F(2,3))
    assert sum(p)==sum(q)==1 and min(p+q)>0
    assert odds(p)==F(500,343) and odds(q)==F(26353,21296)
    for n in [3,4,9,30]:
      c=(n%3,n//3,n//3,n//3,0)
      items=fibre(c)
      for profile in [p,q]:
        observed=[weight(t,profile) for t in items]
        predicted=[coefficient(t)*odds(profile)**(t[0]-c[0]) for t in items]
        z=sum(observed); v=sum(predicted)
        assert [w/z for w in observed]==[w/v for w in predicted]
    print(f'PASS: {checked} tables; all fibres and sharp bounds for n <= {max_n}; exact conditional weights at n=3,4,9,30; positive four-state examples.')

if __name__=='__main__':
    parser=argparse.ArgumentParser(); parser.add_argument('--max-n',type=int,default=15)
    check(parser.parse_args().max_n)
