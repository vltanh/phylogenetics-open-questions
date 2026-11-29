#!/usr/bin/env python3
"""Exact independent checks of the full PoMo matrices and forbidden coordinates."""
from fractions import Fraction as F
from itertools import combinations

def model(k,n,mu,d):
    pairs=list(combinations(range(k),2))
    states=[('f',a) for a in range(k)]+[('p',a,b,i) for a,b in pairs for i in range(1,n)]
    idx={s:i for i,s in enumerate(states)}
    q=[[F(0) for _ in states] for _ in states]
    for a in range(k):
        for b in range(k):
            if a==b:continue
            target=('p',a,b,1) if a<b else ('p',b,a,n-1)
            q[idx[('f',a)]][idx[target]]=mu[a][b]
    for a,b in pairs:
        for i in range(1,n):
            source=idx[('p',a,b,i)]
            lo=('f',a) if i==1 else ('p',a,b,i-1)
            hi=('f',b) if i==n-1 else ('p',a,b,i+1)
            for target in (lo,hi):q[source][idx[target]]=d*F(i*(n-i),n)
    for i,row in enumerate(q):row[i]=-sum(row)
    return states,idx,q

def entry_product(q,r,i,j):return sum(q[i][t]*r[t][j] for t in range(len(q)))

def main():
    checks=0
    for k in range(2,7):
        mu=[[F(2+a+3*b,11) for b in range(k)] for a in range(k)]
        nu=[[F(5+2*a+b,13) for b in range(k)] for a in range(k)]
        for n in range(2,11):
            states,idx,q=model(k,n,mu,F(2,3))
            _,_,r=model(k,n,nu,F(5,7))
            assert all(sum(row)==0 for row in q+r)
            for a in range(k):
                for b in range(k):
                    if a==b:continue
                    target=('f',b) if n==2 else (('p',a,b,2) if a<b else ('p',b,a,n-2))
                    i,j=idx[('f',a)],idx[target]
                    assert q[i][j]==r[i][j]==0
                    bracket=entry_product(q,r,i,j)-entry_product(r,q,i,j)
                    expected=(F(5,7)*mu[a][b]-F(2,3)*nu[a][b])*F(n-1,n)
                    assert bracket==expected,(k,n,a,b,bracket,expected)
                    checks+=1
    print(f'PASS: {checks} exact commutator coordinates; all matrices have row sums zero.')

if __name__=='__main__':main()
