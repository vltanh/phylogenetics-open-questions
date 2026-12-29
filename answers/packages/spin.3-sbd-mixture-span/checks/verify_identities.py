#!/usr/bin/env python3
"""Exact independent checks of the finite-difference proof and sparse residuals."""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod
from invariants import residuals


def subsets(s):
    s=tuple(s)
    for j in range(len(s)+1):
        yield from (frozenset(t) for t in combinations(s,j))


def check(pi,n):
    k=len(pi); eps=prod(pi)/2
    a=next((a for a in range(k) if pi[a]<F(1,2)),0)
    u=[F(int(r==a))-pi[a] for r in range(k)]
    x=tuple(i%k for i in range(n))
    v=[[F(int(x[i]==b))-pi[b] for b in range(k)] for i in range(n)]
    patterns=list(product(range(k),repeat=n))
    stars={}
    for s in subsets(range(n)):
        mats=[[[pi[b]+(eps*u[r]*v[i][b] if i in s else 0)
                 for b in range(k)] for r in range(k)] for i in range(n)]
        assert all(z>0 for m in mats for row in m for z in row)
        assert all(sum(row)==1 for m in mats for row in m)
        assert all(sum(pi[r]*m[r][b] for r in range(k))==pi[b]
                   for m in mats for b in range(k))
        stars[s]=[sum(pi[r]*prod(mats[i][r][y[i]] for i in range(n))
                      for r in range(k)) for y in patterns]
    checks=0
    for s in subsets(range(n)):
        moment=sum(pi[r]*u[r]**len(s) for r in range(k))
        if pi[a]<F(1,2) and len(s)>=2: assert moment>0
        if pi==(F(1,2),F(1,2)):
            assert (moment==0)==(len(s)%2==1)
        for idx,y in enumerate(patterns):
            lhs=sum((-1)**len(d)*stars[s-d][idx] for d in subsets(s))
            rhs=eps**len(s)*moment*prod(v[i][y[i]] if i in s else pi[y[i]] for i in range(n))
            assert lhs==rhs
            checks+=1
    return checks


def main():
    identities=sum(check(pi,n) for pi,n in [((F(1,2),F(1,2)),4),
        ((F(1,3),F(2,3)),4),((F(1,3),)*3,3),
        ((F(1,4),F(1,4),F(1,2)),3),((F(1,4),)*4,3)])
    result=residuals(['1/2','1/2'],{'0,0,0':1,'0,1,1':1,'1,0,1':1,'1,1,0':1})
    assert all(F(z)==0 for row in result['singleton_residuals'] for z in row)
    assert result['all_constraints_zero'] is False
    assert residuals(['1/3','2/3'],{'0,0,0':1,'1,1,1':2})['all_constraints_zero']
    print(f'PASS: {identities} exact coefficient identities, all witness kernels positive/stationary; binary exceptional residual regression passed.')

if __name__=='__main__': main()
