#!/usr/bin/env python3
"""Exact rational checks independent of the Lean source; no third-party modules."""
from fractions import Fraction as F
from itertools import product
import argparse
import json


def root(s, n):
    return 1 / (1 + s * n)


def escape(s, r, n):
    return r * n / (1 + (s + r) * n)


def response(p, n, s):
    return sum((w * root(s, x) for w, x in zip(p, n)), F(0))


def mean(p, n, s):
    return sum((w * x * root(s, x) for w, x in zip(p, n)), F(0)) / response(p, n, s)


def direct_within(p, n, s, r):
    # Direct enumeration of independent terminal and root branch sizes.
    return sum((p[i] * p[j] * ((1 - escape(s, r, n[i])) * root(s, n[i]) +
                escape(s, r, n[i]) * root(s, n[j]))
               for i in range(len(p)) for j in range(len(p))), F(0))


def pair_gap(s, r, a, b):
    return r * s * (a - b)**2 / ((1 + (s+r)*a) * (1 + (s+r)*b) *
                               (1 + s*a) * (1 + s*b))


def cross_gap(s, t, a, b):
    return (a-b)**2 / ((1+s*a)*(1+s*b)*(1+t*a)*(1+t*b))


def calculate(p, n, s, r):
    rs = response(p, n, s)
    rc = response(p, n, s+r)
    w = rc + r/(s+r)*(1-rc)*rs
    b = r/(r+s)*rs
    return dict(root_response=rs, within_response=w, between_response=b,
                between_calibration=mean(p, n, s),
                within_calibration=(1/w-1)/s,
                within_asd=F(3,4)*(1-w), between_asd=F(3,4)*(1-b))


def checks():
    counts = dict(laws=0, kernel_identities=0, rate_comparisons=0, families=0,
                  geometric_crossovers=0, quantified_factor_witnesses=0)
    values = (F(1,5), F(1), F(7,2), F(9))
    laws = [((F(1),),(x,)) for x in values]
    laws += [((w,1-w),(a,b)) for w in (F(1,4), F(1,2), F(2,3))
             for a,b in product(values, repeat=2)]
    laws += [((F(1,6), F(1,3), F(1,2)), n) for n in product(values,repeat=3)]
    laws += [((F(1,10),F(1,5),F(3,10),F(2,5)), n)
             for n in product(values,repeat=4)]
    for p,n in laws:
        counts['laws'] += 1
        assert sum(p)==1
        assert mean(p,n,F(0))==sum(w*x for w,x in zip(p,n))
        for s,r in product((F(1,8),F(1),F(5)), repeat=2):
            result=calculate(p,n,s,r)
            R=response(p,n,s)
            W=direct_within(p,n,s,r)
            assert result['within_response']==W
            assert root(s,result['between_calibration'])==R
            G=sum((p[i]*p[j]*pair_gap(s,r,n[i],n[j])
                   for i in range(len(p)) for j in range(len(p))), F(0))/2
            assert W-R==G
            assert (W==R)==(len(set(n))==1)
            if len(set(n))>1:
                assert result['within_calibration']<result['between_calibration']
            counts['kernel_identities'] += 1
        for s,t in ((F(0),F(1)),(F(1,10),F(1)),(F(1),F(7))):
            gap=sum((p[i]*p[j]*cross_gap(s,t,n[i],n[j])
                     for i in range(len(p)) for j in range(len(p))), F(0))
            rhs=(t-s)*gap/(2*response(p,n,s)*response(p,n,t))
            assert mean(p,n,s)-mean(p,n,t)==rhs
            assert (rhs>0)==(len(set(n))>1)
            counts['rate_comparisons'] += 1
    for x in range(1,101):
        x=F(x)
        low=mean((F(1,2),F(1,2)), (1/x**2,F(1)), F(1))
        high=mean((F(1,2),F(1,2)), (F(1),x**2), F(1))
        assert low==(x*x+3)/(3*x*x+1)
        assert high==(1+3*x*x)/(3+x*x)
        assert low/(1/x)>=x/3 and x/high>=x/3
        counts['families'] += 1
    for aroot,broot in product((1,2,3,5),repeat=2):
        if aroot == broot:
            continue
        a,b,g=F(aroot**2),F(broot**2),F(aroot*broot)
        for s in (F(0),1/g,F(2)/g):
            m=mean((F(1,2),F(1,2)),(a,b),s)
            assert m-g==(a+b-2*g)*(1-s*g)/(2+s*(a+b))
            assert (m==g)==(s*g==1)
            counts['geometric_crossovers'] += 1
    for B in map(F,(-100,-1,0,1,2,100,10**6)):
        x=3*(abs(B)+1)
        assert x>=1
        low=mean((F(1,2),F(1,2)),(1/x**2,F(1)),F(1))
        high=mean((F(1,2),F(1,2)),(F(1),x**2),F(1))
        assert B<low/(1/x) and B<x/high
        assert (1/x)**2 == 1/x**2
        counts['quantified_factor_witnesses'] += 1
    # A concrete model discrepancy, exact rather than rounded.
    witness=calculate((F(1,2),F(1,2)),(F(1),F(4)),F(1),F(2))
    return {**counts, 'witness': {k:str(v) for k,v in witness.items()}}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--law', help='JSON list [[weight,size], ...], rational strings accepted')
    parser.add_argument('--s', default='1', help='JC Laplace scale 8*mu/3')
    parser.add_argument('--r', default='2', help='exponential split-age rate; 2*lambda for cited Yule convention')
    args=parser.parse_args()
    if args.law:
        pairs=json.loads(args.law)
        p=tuple(F(str(w)) for w,n in pairs); n=tuple(F(str(n)) for w,n in pairs)
        s,r=F(args.s),F(args.r)
        if not p or any(w<=0 for w in p) or any(x<=0 for x in n) or sum(p)!=1 or s<=0 or r<=0:
            parser.error('positive sizes/weights/rates and weights summing to one required')
        print(json.dumps({k:str(v) for k,v in calculate(p,n,s,r).items()},indent=2))
    else:
        print(json.dumps(checks(),indent=2))


if __name__=='__main__':
    main()
