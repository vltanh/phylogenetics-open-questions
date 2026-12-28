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

def compatible(x,y):
    return not x&y or x<=y or y<=x


def hierarchies(n):
    """Enumerate all laminar proper internal cluster families on range(n)."""
    choices = [frozenset(c) for k in range(2,n) for c in combinations(range(n),k)]
    def grow(prefix,start):
        yield prefix
        if len(prefix)==n-2:
            return
        for j in range(start,len(choices)):
            x = choices[j]
            if all(compatible(x,y) for y in prefix):
                yield from grow(prefix+(x,),j+1)
    yield from grow((),0)


def loss(s,c):
    m = len(s&c)
    return Fraction(m-int(0<m<len(s)),len(s))


def positive_null(rows,width):
    """Solve Bz = 0, z >= 1 by enumerating independent column supports of z-1."""
    if not rows or all(sum(row)==0 for row in rows):
        return [Fraction(1)]*width
    a = [list(row)+[-sum(row)] for row in rows]
    r = rank(rows,width)
    if r==width:
        return None
    for cols in combinations(range(width),r):
        b = [[row[c] for c in cols]+[row[-1]] for row in a]
        for j in range(r):
            p = next((i for i in range(j,len(b)) if b[i][j]),None)
            if p is None:
                break
            b[j],b[p] = b[p],b[j]
            b[j] = [x/b[j][j] for x in b[j]]
            for i in range(len(b)):
                if i!=j and b[i][j]:
                    b[i] = [x-b[i][j]*y for x,y in zip(b[i],b[j])]
        else:
            if any(row[-1] for row in b[r:]) or any(row[-1]<0 for row in b[:r]):
                continue
            z = [Fraction(1)]*width
            for j,c in enumerate(cols):
                z[c] += b[j][-1]
            assert all(sum(x*y for x,y in zip(row,z))==0 for row in rows)
            return z
    return None


def collision(T,U,samples):
    """Strictly positive witnesses for matching observations, or None."""
    rows = [[loss(s,c) for c in T]+[-loss(s,c) for c in U] for s in samples]
    base = rows[0] if rows else [Fraction(0)]*(len(T)+len(U))
    z = positive_null([[x-y for x,y in zip(row,base)] for row in rows[1:]],len(base))
    if z is None:
        return None
    c = sum(a*b for a,b in zip(z,base))
    root = 1+sum(z)+abs(c)
    return ((root+c,dict(zip(T,z[:len(T)]))),(root,dict(zip(U,z[len(T):]))))


def check_pair(left,right,samples):
    """Evaluate the actual crossing cuts and pendant lengths of both witnesses."""
    def value(pair,s):
        h,w = pair
        assert all(t>0 for t in w.values()) and h>sum(w.values())
        pendant = sum(h-sum(t for c,t in w.items() if i in c) for i in s)
        return pendant+sum(t for c,t in w.items() if s&c and s-c)
    assert all(value(left,s)==value(right,s) for s in samples)


def classify(n,clusters,observations):
    """Return lasso decisions and witnesses for failures of topology or corralling."""
    T = tuple(map(frozenset,clusters))
    samples = tuple(map(frozenset,observations))
    X = frozenset(range(n))
    if (n<3 or len(T)!=len(set(T)) or any(not (c<X and len(c)>=2) for c in T)
            or any(not compatible(x,y) for x,y in combinations(T,2))
            or any(not (s<=X and len(s)>=2) for s in samples)):
        raise ValueError("Expected proper laminar clusters and subsets of at least two taxa")
    matrix = [[1]+[loss(s,c) for c in T] for s in samples]
    weights = rank(matrix,len(T)+1)==len(T)+1
    top = weak = None
    for U in hierarchies(n):
        if set(T)==set(U) or (top is not None and set(T)<=set(U)):
            continue
        witness = collision(T,U,samples)
        if witness is None:
            continue
        check_pair(*witness,samples)
        top = witness
        if not set(T)<=set(U):
            weak = witness
            break
    assert not samples or weak is not None or weights
    return dict(equidistant=weights,weak=weak is None,topological=top is None,
                strong=weights and top is None,topology_witness=top,corral_witness=weak)


def verify_decisions():
    for n in (3,4):
        X = frozenset(range(n))
        pairs = list(combinations(range(n),2))
        for T in hierarchies(n):
            nodes = (X,)+T+tuple(frozenset([i]) for i in X)
            groups = []
            for v in (X,)+T:
                children = [c for c in nodes if c<v and not any(c<d<v for d in nodes)]
                groups.append([{frozenset((i,j)) for i in c for j in d}
                               for c,d in combinations(children,2)])
            for mask in range(1<<len(pairs)):
                samples = {frozenset(x) for j,x in enumerate(pairs) if mask>>j&1}
                result = classify(n,T,samples)
                assert result['equidistant']==all(any(samples&g for g in row) for row in groups)
                assert result['topological']==all(samples&g for row in groups for g in row)
                if len(T)==n-2:
                    assert result['weak']==result['equidistant']
            for k in range(3,n+1):
                samples = list(combinations(range(n),k))
                classify(n,T,samples)
    T = ((1,2),(3,4),(1,2,3,4))
    S = [(0,1,2),(0,2,4),(1,2,4),(1,3,4)]
    v = classify(5,T,S)
    assert v["equidistant"] and not v["weak"]
    assert classify(5,T,combinations(range(5),3))["strong"]
    assert classify(5,T,S+[(1,2)])["equidistant"]
    assert classify(4,[],[])["weak"] and not classify(4,[],[])["equidistant"]
    assert not classify(4,[(1,2)],[])["weak"]


if __name__=='__main__':
    verify_decisions()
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
