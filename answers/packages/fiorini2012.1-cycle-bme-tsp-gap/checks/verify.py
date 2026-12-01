#!/usr/bin/env python3
"""Exact finite checks for the unrestricted cycle proof.

No floating point or solver is used. Default: all labelled binary trees through
seven leaves, validating literal graph boundaries and clade certificates.
--optima also reproduces the independent minimum-score table through nine.
These checks support, and do not substitute for, the manuscript proof.
"""
import argparse,json
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations

def trees(n):
    if n==3:
        yield [(0,-1),(1,-1),(2,-1)];return
    for t in trees(n-1):
        v=-(n-2)
        for i,(a,b) in enumerate(t):
            yield t[:i]+t[i+1:]+[(a,v),(b,v),(n-1,v)]

def component(adj,a,b):
    seen={b};stack=[b]
    for u in stack:
        for v in adj[u]:
            if v!=a and v not in seen:seen.add(v);stack.append(v)
    return seen

def incompatible(A,B,X):return bool(A&B and A-B and B-A and X-(A|B))

def weights(adj,n):
    out={}
    for a in range(n):
        ds={a:0};stack=[a]
        for u in stack:
            for v in adj[u]:
                if v not in ds:ds[v]=ds[u]+1;stack.append(v)
        for b in range(a+1,n):out[frozenset((a,b))]=Q(1,2**(ds[b]-1))
    return out

def clades(adj,v,X):
    out=[]
    for branch,child in enumerate(sorted(adj[v])):
        depth={child:0};parent={child:v};order=[child]
        for u in order:
            for w in adj[u]:
                if w!=parent[u]:parent[w]=u;depth[w]=depth[u]+1;order.append(w)
        leaves={}
        for u in reversed(order):
            leaves[u]=frozenset({u}) if u in X else frozenset().union(
                *(leaves[w] for w in adj[u] if w!=parent[u]))
            out.append((branch,leaves[u],Q(1,2**depth[u])))
    return out

def score_integer(es,n):
    adj=defaultdict(list)
    for a,b in es:adj[a].append(b);adj[b].append(a)
    value=0
    for a in range(n):
        stack=[(a,None,0)]
        while stack:
            u,p,d=stack.pop()
            if u>a and u>=0:value+=min(u-a,n-u+a)*2**(n-1-d)
            stack.extend((v,u,d+1) for v in adj[u] if v!=p)
    return value

def verify(max_n=7):
    nt=nf=nc=nd=0
    for n in range(3,max_n+1):
        X=frozenset(range(n));m=n//2
        intervals=[frozenset((s+j)%n for j in range(m)) for s in range(n)]
        classes=[intervals[:m],intervals[m:2*m]]
        for a,b in combinations(X,2):
            assert sum((a in S)!=(b in S) for S in intervals)==2*min(b-a,n-b+a)
        for F in classes:assert all(incompatible(A,B,X) for A,B in combinations(F,2))
        for es in trees(n):
            nt+=1;adj=defaultdict(set)
            for a,b in es:adj[a].add(b);adj[b].add(a)
            W=weights(adj,n)
            for a in X:assert sum(w for e,w in W.items() if a in e)==1
            sides=[(a,b,component(adj,a,b)&X) for a,b in es]
            cut=lambda S:sum(w for e,w in W.items() if len(e&S)==1)
            total=sum(cut(S) for S in intervals)
            assert total==Q(score_integer(es,n),2**(n-3))
            for h in range(8):
                C=3*h+4+Q(3*n,2**h)
                assert 2*n-2*C-(n%2)<=total
            for F in classes:
                low=[];displayed=0
                for S in F:
                    w=cut(S);assert w>=1;nc+=1
                    if w>=2:continue
                    boundary=[(a,b) for a,b,A in sides
                              if A&S and A-S and (X-A)&S and (X-A)-S]
                    if not boundary:
                        assert w==1;displayed+=1;continue
                    verts=set().union(*(set(e) for e in boundary))
                    deg=defaultdict(int)
                    for a,b in boundary:deg[a]+=1;deg[b]+=1
                    assert max(deg.values())==2 or len(boundary)==1
                    assert 2-w==Q(1,2**len(boundary))
                    low.append((S,2-w,verts))
                assert displayed<=1
                if not low:continue
                common=set.intersection(*(z[2] for z in low));assert common
                v=min(common);cs=clades(adj,v,X);reps=[]
                for S,deficit,_ in low:
                    cand=[(a,b) for a,b in combinations(cs,2)
                          if a[0]!=b[0] and (a[1]|b[1]) in (S,X-S)]
                    assert cand
                    a,b=cand[0]
                    assert a[2]*b[2]==deficit
                    if a[0]>b[0]:a,b=b,a
                    reps.append((a,b));nd+=1
                for (a,b),(c,d) in combinations(reps,2):
                    if (a[0],b[0],a[1])==(c[0],d[0],c[1]):assert not b[1]&d[1]
                nf+=1
    return {'trees':nt,'cut_values':nc,'nonempty_low_families':nf,'two_clade_certificates':nd}

def optima():
    rows=[]
    expected=['3','5','27/4','9','11','53/4','245/16']
    for n in range(3,10):
        best=None;count=0;total=0
        for t in trees(n):
            total+=1;z=score_integer(t,n)
            if best is None or z<best:best=z;count=1
            elif z==best:count+=1
        value=Q(best,2**(n-3));assert str(value)==expected[n-3]
        rows.append({'n':n,'optimum':str(value),'optimal_trees':count,'all_trees':total})
    return rows

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--optima',action='store_true');a=p.parse_args()
    result=verify()
    if a.optima:result['optima']=optima()
    print(json.dumps(result,indent=2));print('PASS: exact cycle decomposition, boundaries, reanchoring, and fiber packing')
