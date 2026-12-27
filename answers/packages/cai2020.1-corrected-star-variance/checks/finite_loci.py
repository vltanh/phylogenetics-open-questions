#!/usr/bin/env python3
"""Exact finite-locus star baseline. Only Python's standard library is needed.

For m complete, independent gene trees and one symmetric quartet outlier rule,
compute its actual mean, overlap-2/3 joint probabilities, Var(Z), E[Z] and E[Z^2].
Pearson and G rules use certified rational enclosures of logarithms. The default method uses O(m^3) arithmetic and O(m^2) count states. A separate
O(m^5) full-distribution implementation is retained for independent checks.
"""
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as F
from math import comb, factorial, prod
import argparse, json

J2=((37,19,19),(19,28,28),(19,28,28)); D2=225
J3=((3,1,1),(1,3,1),(1,1,3)); D3=15

@lru_cache(None)
def log_bounds(x, terms=40):
    """Lower/upper rational bounds for ln(x), from the positive atanh series."""
    x=F(x)
    if x<=0: raise ValueError('log argument must be positive')
    k=0
    while x>=2: x/=2; k+=1
    while x<1: x*=2; k-=1
    def base(y):
        r=(y-1)/(y+1)
        lo=2*sum((r**(2*i+1)/F(2*i+1) for i in range(terms)),F())
        rem=2*r**(2*terms+1)/F(2*terms+1)/(1-r*r)
        return lo,lo+rem
    a,b=base(x);c,d=base(F(2))
    return (a+k*c,b+k*d) if k>=0 else (a+k*d,b+k*c)

def outlier_rule(m, method='pearson', alpha=F(1,20)):
    if m<0 or not 0<alpha<1: raise ValueError('m>=0 and 0<alpha<1 required')
    @lru_cache(None)
    def rule(counts):
        if sum(counts)!=m or min(counts)<0: raise ValueError('invalid counts')
        if m==0: return False
        terms=20
        while True:
            lo,hi=log_bounds(1/alpha,terms)
            if method=='pearson':
                s=F(3*sum(x*x for x in counts)-m*m,2*m)
                if s>hi:return True
                if s<lo:return False
            elif method=='g':
                # Exponentiate G/2=sum n_i log(3n_i/m), with 0^0=1.
                return alpha.numerator*3**m*prod(x**x for x in counts) > alpha.denominator*m**m
            else: raise ValueError('method must be pearson or g')
            terms*=2
            if terms>1280: raise ArithmeticError('critical-value comparison unresolved')
    return rule

def single_mean(m,rule):
    num=0
    for a in range(m+1):
        for b in range(m-a+1):
            c=m-a-b
            if rule((a,b,c)): num+=comb(m,a)*comb(m-a,b)
    return F(num,3**m)

def pair_distribution(m,weights,denom):
    """Four free counts; the third count on each side equals k minus its first two."""
    layer={(0,0,0,0):1}
    peak=1;operations=0
    for k in range(m):
        nxt=defaultdict(int)
        for (a,b,c,d),v in layer.items():
            for i in range(3):
                for j in range(3):
                    nxt[(a+(i==0),b+(i==1),c+(j==0),d+(j==1))]+=v*weights[i][j]
                    operations+=1
        layer=dict(nxt)
        peak=max(peak,len(layer))
        assert sum(layer.values())==denom**(k+1)
        assert len(layer)==comb(k+3,2)**2 # all entries are strictly positive
    return layer,denom**m,peak,operations

def pair_tail(m,rule,weights,denom):
    layer,total,peak,ops=pair_distribution(m,weights,denom)
    left=right=joint=0
    for (a,b,c,d),w in layer.items():
        x=rule((a,b,m-a-b));y=rule((c,d,m-c-d))
        if x:left+=w
        if y:right+=w
        if x and y:joint+=w
    p=single_mean(m,rule)
    assert F(left,total)==p==F(right,total)
    return F(joint,total),peak,ops

def compressed_pair2(m,rule):
    # Conditional on the two category-0 flags, all other labels are independent fair coins.
    f=[sum(comb(m-k,j) for j in range(m-k+1) if rule((k,j,m-k-j))) for k in range(m+1)]
    layer={(0,0):1};ops=0
    for t in range(m):
        nxt=defaultdict(int)
        for (a,b),v in layer.items():
            for da,db,w in [(1,1,37),(1,0,38),(0,1,38),(0,0,112)]:
                nxt[a+da,b+db]+=v*w;ops+=1
        layer=dict(nxt)
        assert len(layer)==(t+2)**2
        assert sum(layer.values())==225**(t+1)
    numerator=sum(w*f[a]*f[b]*2**(a+b) for (a,b),w in layer.items())
    return F(numerator,900**m),(m+1)**2,ops

def compressed_pair3(m,rule):
    # J3 = (2/15) I + (1/15) 11^T. Common categories have integer weight2;
    # independent category pairs have weight1. Both are divided by15 per locus.
    layer={(a,b):int(rule((a,b,m-a-b))) for a in range(m+1) for b in range(m-a+1)}
    numerator=0;ops=0
    for k in range(m,-1,-1):
        for (a,b),v in layer.items():
            c=k-a-b
            ways=comb(m,k)*comb(k,a)*comb(k-a,b)
            numerator+=ways*2**k*v*v;ops+=1
        if k:
            layer={(a,b):layer[a+1,b]+layer[a,b+1]+layer[a,b]
                   for a in range(k) for b in range(k-a)}
            ops+=3*len(layer)
    return F(numerator,15**m),comb(m+2,2),ops

def baseline(n,m,method='pearson',alpha=F(1,20)):
    if n<4:raise ValueError('at least four taxa required')
    rule=outlier_rule(m,method,alpha)
    p=single_mean(m,rule)
    b2,peak2,ops2=compressed_pair2(m,rule)
    b3,peak3,ops3=compressed_pair3(m,rule)
    N=comb(n,4);c2=3*(n-4)*(n-5);c3=4*(n-4)
    var=(p*(1-p)+c2*(b2-p*p)+c3*(b3-p*p))/(alpha*(1-alpha))
    bias_sq=N*(p-alpha)**2/(alpha*(1-alpha))
    return dict(n=n,m=m,method=method,alpha=alpha,outlier_probability=p,joint_overlap2=b2,
                joint_overlap3=b3,variance=var,bias_squared=bias_sq,
                second_moment=var+bias_sq,quartets=N,peak_states=max(peak2,peak3),
                arithmetic_updates=ops2+ops3)

def jsonable(d):
    return {k:dict(exact=str(v),decimal=float(v)) if isinstance(v,F) else v for k,v in d.items()}

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--taxa',type=int,default=23);ap.add_argument('--loci',type=int,default=12)
    ap.add_argument('--method',choices=['pearson','g'],default='pearson')
    ap.add_argument('--alpha',default='1/20');a=ap.parse_args()
    print(json.dumps(jsonable(baseline(a.taxa,a.loci,a.method,F(a.alpha))),indent=2))
