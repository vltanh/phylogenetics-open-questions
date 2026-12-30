#!/usr/bin/env python3
"""Independent exact arithmetic checks; these are examples, not substitutes for Lean proofs."""
from fractions import Fraction as Q
from itertools import combinations, product

def d(x,y):
    z=[a-b for a,b in zip(x,y)]
    return max(z)-min(z)

def sample(u,labels,eps):
    return [tuple(a-(eps if lab==i else 0) for a,lab in zip(u,labels))
            for i in range(max(labels)+1)]

def ultrametric(x,n):
    pairs=list(combinations(range(n),2))
    lookup=dict(zip(pairs,x))
    assert all(v>0 for v in x)
    for a,b,c in combinations(range(n),3):
        ds=sorted([lookup[a,b],lookup[a,c],lookup[b,c]])
        assert ds[-1]==ds[-2]

u=(Q(2),Q(4),Q(6),Q(4),Q(6),Q(6))
labels=(0,1,2,1,2,2)
v=sample(u,labels,Q(1))
assert v==[(1,4,6,4,6,6),(2,3,6,3,6,6),(2,4,5,4,5,5)]
ultrametric(u,4)
for row in v:
    ultrametric(row,4)
    assert d(u,row)==1
    assert all((u[i]<=u[j])==(row[i]<=row[j]) for i in range(6) for j in range(6))
for i,j in combinations(range(3),2): assert d(v[i],v[j])==2
for i in range(3):
    assert sum(d(u,v[j]) for j in range(3) if j!=i)==2
    assert sum(d(v[i],v[j]) for j in range(3) if j!=i)==4
checks=0
for labs in [(0,1,2),(0,1,2,0),(0,1,2,1,2,2),(0,1,2,3),(0,1,2,3,0,1)]:
    for eps in [Q(0),Q(1,2),Q(1),Q(3)]:
        center=tuple(Q(i*i,3) for i in range(len(labs)))
        observations=sample(center,labs,eps)
        for offset in product([Q(-2),Q(-1,2),Q(0),Q(1),Q(3)],repeat=len(labs)):
            candidate=tuple(a+b for a,b in zip(center,offset))
            lhs=sum(d(candidate,row) for row in observations)
            assert lhs >= len(observations)*eps+d(candidate,center)
            checks+=1
# Sharpness of the coefficient of d(x,u): raise one whole block by δ≤ε.
for eps in [Q(1,2),Q(1),Q(3)]:
    for delta in [eps/4,eps/2,eps]:
        observations=sample(u,labels,eps)
        candidate=tuple(a+(delta if lab==0 else 0) for a,lab in zip(u,labels))
        assert sum(d(candidate,row) for row in observations)==3*eps+d(candidate,u)
print('Exact four-taxon ultrametric, distance-order, essentiality and separation checks passed.')
print(f'Global-gap checks passed for {checks} exact rational candidates and nine sharpness examples.')
