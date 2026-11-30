#!/usr/bin/env python3
"""Exact all-order subtree matrix sanity checks (standard-library fractions)."""
from itertools import combinations
from fractions import Fraction
import json

def rank(rows, n):
    a = [[Fraction(x) for x in r] for r in rows]
    piv = 0
    for c in range(n):
        j = next((j for j in range(piv,len(a)) if a[j][c]), None)
        if j is None: continue
        a[piv],a[j] = a[j],a[piv]
        f = a[piv][c]
        a[piv] = [x/f for x in a[piv]]
        for j in range(len(a)):
            if j != piv and a[j][c]:
                f=a[j][c]
                a[j] = [x-f*y for x,y in zip(a[j],a[piv])]
        piv += 1
        if piv == n: break
    return piv

counter={"rows":0,"models":0,"linearity":0}
for n in range(3,9):
    # Rooted caterpillar: v_i joins leaves 0..i+1, v0 joins leaves 0,1.
    children = {i:([0,1] if i==0 else [("v",i-1),i+1]) for i in range(n-1)}
    parent = {}
    for v,cs in children.items():
        for c in cs: parent[c]=v
    descendants={}
    for v in range(n-1):
        descendants[v]={0,1} if v==0 else descendants[v-1]|{v+1}
    edges=[]
    for v,cs in children.items():
        for child in cs:
            side=descendants[child[1]] if isinstance(child,tuple) else {child}
            edges.append((v,child,set(side)))
    h=[Fraction(i+1) for i in range(n-1)]
    for k in range(2,n):
        rows=[]
        for tup in combinations(range(n),k):
            A=set(tup); row=[0]*(n-1); total=Fraction(0)
            for p,c,C in edges:
                if A&C and A-C:
                    row[p]+=1
                    if isinstance(c,tuple): row[c[1]]-=1
                    total+=h[p]-(h[c[1]] if isinstance(c,tuple) else 0)
            assert sum(Fraction(a)*b for a,b in zip(row,h))==total
            rows.append(row)
            counter["linearity"]+=1
        assert 0 <= rank(rows,n-1) <= n-1
        counter["rows"]+=len(rows)
        counter["models"]+=1
print(json.dumps(counter,sort_keys=True))
