#!/usr/bin/env python3
"""Exact independent graph-DP checks. No Lean invocation or random numerics."""
from fractions import Fraction as F
from itertools import combinations
import json


def subsets(xs):
    xs = tuple(xs)
    for k in range(len(xs)+1):
        yield from map(set, combinations(xs, k))


def cells(n, m):
    return {(n-m+j+1, j+1) for j in range(m)}


def weight(n, m, r=F(1,2), t=F(1,8), p=F(1,4), a=F(1,8)):
    return (1-r)*(r*p)**(n-m)*(1-t)*(t*a)**m*(1-r)*(r*p)**(n-m)


def forward(n, mask=None, r=F(1,2), t=F(1,8), p=F(1,4), a=F(1,8)):
    """3-state DAG evaluation from primitive transitions, including silent exits."""
    dp = {(0,0,0): F(1)}
    for i in range(n+1):
        for j in range(n+1):
            for state in range(3):
                v = dp.get((i,j,state), F(0))
                if state == 0:
                    dp[i,j,1] = dp.get((i,j,1),F(0)) + (1-r)*v
                    if i<n:
                        dp[i+1,j,0] = dp.get((i+1,j,0),F(0)) + r*p*v
                elif state == 1:
                    dp[i,j,2] = dp.get((i,j,2),F(0)) + (1-t)*v
                    if i<n and j<n and (mask is None or (i+1,j+1) in mask):
                        dp[i+1,j+1,1] = dp.get((i+1,j+1,1),F(0)) + t*a*v
                elif j<n:
                    dp[i,j+1,2] = dp.get((i,j+1,2),F(0)) + r*p*v
    return dp.get((n,n,2),F(0))*(1-r)


def exact_uniform_sample(n, draw):
    """draw is a uniform integer 0..n; output the actual two aligned strings."""
    if not 0 <= draw <= n:
        raise ValueError('draw must lie in 0..n')
    k = n-draw
    return 'A'*n + '-'*k, '-'*k + 'A'*n


def optimal_uniform_mask(n, mass=F(19,20)):
    """Smallest match-layer mask that retains at least the requested mass."""
    if n < 0 or not 0 < mass <= 1:
        raise ValueError('n>=0 and 0<mass<=1 required')
    q = (mass.numerator*(n+1)+mass.denominator-1)//mass.denominator
    return set().union(*(cells(n,m) for m in range(q)))


def main():
    counts = {'raw_likelihoods':0, 'all_masks':0, 'all_history_subsets':0,
              'geometric_perturbations':0, 'literal_samples':0, 'large_certificates':0}
    assert 4*F(1,8)+12*F(1,24)==1
    assert 4*F(1,4)==1
    for n in range(15):
        expected=F(7,32)*F(1,8)**(2*n)
        assert all(weight(n,m)==expected for m in range(n+1))
        assert forward(n)==(n+1)*expected
        counts['raw_likelihoods']+=1
        for m in range(n+1):
            x,y=exact_uniform_sample(n,m)
            assert x.replace('-','')==y.replace('-','')=='A'*n
            assert len(x)==len(y)==2*n-m
            assert sum(a!='-' and b!='-' for a,b in zip(x,y))==m
            counts['literal_samples']+=1
    for n in range(5):
        whole=set().union(*(cells(n,m) for m in range(n+1)))
        observed={}
        total=forward(n)
        for mask in subsets(sorted(whole)):
            retained={m for m in range(n+1) if cells(n,m)<=mask}
            q=len(retained)
            assert len(mask)>=q*(q-1)//2
            assert forward(n,mask)/total==F(q,n+1)
            observed[q]=min(observed.get(q,10**9),len(mask))
            counts['all_masks']+=1
        assert observed=={q:q*(q-1)//2 for q in range(1,n+2)}
    for n in range(9):
        for S in subsets(range(n+1)):
            mask=set().union(*(cells(n,m) for m in S))
            assert len(mask)==sum(S)
            assert len(mask)>=len(S)*(len(S)-1)//2
            if S:
                q=len(S)
                tv=sum(abs((F(1,q) if m in S else 0)-F(1,n+1)) for m in range(n+1))/2
                assert tv==1-F(q,n+1)
            counts['all_history_subsets']+=1
    for n in range(1,9):
        for rho in [F(1,4),F(1,2),F(1),F(3,2),F(2),1+F(1,n)]:
            r,p,a=F(1,2),F(1,4),F(1,8)
            t=rho*F(1,8)
            ws=[weight(n,m,r,t,p,a) for m in range(n+1)]
            common=(1-r)**2*(1-t)*(r*p)**(2*n)
            assert ws==[common*rho**m for m in range(n+1)]
            assert forward(n,r=r,t=t,p=p,a=a)==sum(ws)
            G=sum(rho**m for m in range(n+1))
            assert (1-rho)*G==1-rho**(n+1)
            L,U=min(ws),max(ws)
            for S in subsets(range(n+1)):
                mass=sum(ws[m] for m in S)/sum(ws)
                assert mass*L*(n+1)<=U*len(S)
                counts['geometric_perturbations']+=1
    for n in [10,100,1000]:
        for mass in [F(1,2),F(9,10),F(19,20),F(99,100)]:
            mask=optimal_uniform_mask(n,mass)
            q=(mass.numerator*(n+1)+mass.denominator-1)//mass.denominator
            assert len(mask)==q*(q-1)//2
            counts['large_certificates']+=1
    print(json.dumps(counts,sort_keys=True))

if __name__=='__main__':
    main()
