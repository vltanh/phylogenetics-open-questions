"""Exact rational tests of normal equations and the signed-star obstruction."""
from fractions import Fraction as Q
from itertools import combinations
import random

def topologies(n):
    # Start with the unique three-leaf tree. Add leaves by subdividing edges.
    ts = [((0, -1), (1, -1), (2, -1))]
    for leaf in range(3, n):
        new = -leaf + 1
        ts = [tuple(e for k,e in enumerate(t) if k != i) +
              ((a,new),(b,new),(leaf,new))
              for t in ts for i,(a,b) in enumerate(t)]
    return ts

def columns(t,n):
    pairs = list(combinations(range(n),2))
    adj = {}
    for a,b in t:
        adj.setdefault(a,[]).append(b); adj.setdefault(b,[]).append(a)
    out=[]
    for a,b in t:
        seen={b}; stack=[a]; side=set()
        while stack:
            v=stack.pop()
            if v in seen: continue
            seen.add(v); side.add(v); stack.extend(adj[v])
        out.append([Q((i in side)!=(j in side)) for i,j in pairs])
    return pairs,out

def solve(A,b):
    a=[list(row)+[v] for row,v in zip(A,b)]
    n=len(b)
    for k in range(n):
        j=next(j for j in range(k,n) if a[j][k])
        a[k],a[j]=a[j],a[k]
        p=a[k][k]; a[k]=[x/p for x in a[k]]
        for j in range(n):
            if j!=k:
                p=a[j][k]; a[j]=[x-p*y for x,y in zip(a[j],a[k])]
    return [r[-1] for r in a]

def ols(t,n,D,q):
    pairs,C=columns(t,n)
    w=[Q(q[i]*q[j]) for i,j in pairs]
    d=[Q(D[i][j]) for i,j in pairs]
    dot=lambda a,b: sum(x*y*z for x,y,z in zip(a,b,w))
    l=solve([[dot(c,k) for k in C] for c in C],[dot(c,d) for c in C])
    r=[sum(c[i]*s for c,s in zip(C,l))-d[i] for i in range(len(pairs))]
    assert all(dot(c,r)==0 for c in C)
    return l,dot(r,r)

def metric(n,rng):
    D=[[Q(0) if i==j else Q(rng.randint(1,12)) for j in range(n)] for i in range(n)]
    for i,j in combinations(range(n),2): D[j][i]=D[i][j]
    for k in range(n):
        for i in range(n):
            for j in range(n):
                D[i][j]=min(D[i][j],D[i][k]+D[k][j])
    return D

def main():
    rng=random.Random(1967)
    for n in range(3,7):
        ts=topologies(n)
        # Positive nonmetric signed-star: every topology has an exact
        # signed fit and a negative edge incident to taxon zero.
        D=[[0 if i==j else 1 if i==0 or j==0 else 4
            for j in range(n)] for i in range(n)]
        for t in ts:
            l,sse=ols(t,n,D,[1]*n)
            assert sse==0
            assert next(x for e,x in zip(t,l) if 0 in e)==-1
        for _ in range(10):
            D=metric(n,rng); q=[rng.randint(1,5) for i in range(n)]
            results=[ols(t,n,D,q) for t in ts]
            assert any(min(l)>=0 for l,_ in results)
            for t,(l,_) in zip(ts,results):
                assert all(x>=0 for e,x in zip(t,l) if max(e)>=0)
        print(n,len(ts),"topologies: exact tests passed")
    D=[[0,3,2,2],[3,0,2,2],[2,2,0,3],[2,2,3,0]]
    results=[ols(t,4,D,[1]*4) for t in topologies(4)]
    assert any(sse==0 and min(l)<0 for l,sse in results)
    assert any(min(l)>=0 for l,sse in results)
    print("strict metric quartet distinction passed")

if __name__=="__main__":
    main()
