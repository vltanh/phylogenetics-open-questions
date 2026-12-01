#!/usr/bin/env python3
"""Focused exact regressions, independent of the active-set selection logic."""
from fractions import Fraction as F
from itertools import combinations,product
from random import Random
from copy import deepcopy
import json
from exact_lda import *

checks=0

def check(b):
    global checks
    assert b
    checks+=1

# Clipping row moments against direct centering, including coincident endpoints.
rng=Random(1129)
for case in range(30):
    A=[F(rng.randrange(-3,8)) for _ in range(rng.randrange(1,6))]
    B=[F(rng.randrange(-3,8)) for _ in range(rng.randrange(1,6))]
    cuts=sorted(set(A+B)); am,bm=Moments(A),Moments(B)
    for i in range(len(cuts)-1):
        for j in range(i,len(cuts)-1):
            al,ah=cuts[i:i+2]; bl,bh=cuts[j:j+2]
            for u,v in [(F(0),F(1)),(F(1,3),F(2,3))]:
                a=al+u*(ah-al); b=bl+v*(bh-bl)
                if a>b: continue
                ma,qa=am.cell(al,bh); mb,qb=bm.cell(al,bh)
                w=[a,b,F(1)]
                N,D=fisher(clipped(A,a,b),clipped(B,a,b))
                check(N==(dot(ma,w)-dot(mb,w))**2)
                check(D==sum((w[r]*(qa[r][c]+qb[r][c])*w[c] for r in range(3) for c in range(3)),F(0)))

# Strict improvement on the entire observed-coordinate endpoint family.
A=[F(4),F(8),F(9)]; B=[F(2),F(5),F(8)]
out=optimize_carrier(A,B)
check(out['score']==F(4,21) and out['endpoints']==[F(23,3),F(9)])
observed=[]
for a,b in combinations(sorted(set(A+B)),2):
    N,D=fisher(clipped(A,a,b),clipped(B,a,b))
    if D: observed.append(N/D)
check(max(observed)==F(1,6))
check(verify_kkt(out['Q'],out['ell'],out['G'],out['certificate']))
bad=deepcopy(out['certificate']); bad['w'][0]+=1
check(not verify_kkt(out['Q'],out['ell'],out['G'],bad))
bad=deepcopy(out['certificate']); bad['lambda']+=1
check(not verify_kkt(out['Q'],out['ell'],out['G'],bad))

# Sharp finite bound, including singleton classes. The all-singleton equal case
# has no positive-denominator score and is intentionally excluded.
for m,n in product(range(1,6),repeat=2):
    if m==n==1: continue
    A=[F(0)]*(m-1)+[F(1)]; B=[F(1)]+[F(2)]*(n-1)
    N,D=fisher(A,B)
    check(N/D==2-F(1,m)-F(1,n))
    out=optimize_carrier(A,B)
    check(out['score']==N/D)

# A graph metric supplies independent path/geometry fixtures.
def graph_data(edges):
    vs=sorted({x for u,v,l in edges for x in [u,v]}); n=max(vs)+1
    adj=[[] for _ in range(n)]
    for u,v,l in edges: adj[u].append((v,F(l))); adj[v].append((u,F(l)))
    d=[]; paths={}
    for u in range(n):
        row=[None]*n
        def visit(v,p,length,path):
            row[v]=length; paths[u,v]=set(path+[v])
            for w,l in adj[v]:
                if w!=p: visit(w,v,length+l,path+[v])
        visit(u,-1,F(0),[]); d.append(row)
    return d,paths

graphs=[[(0,1,1),(1,2,2),(2,3,1)],
        [(0,1,1),(0,2,2),(0,3,3),(0,4,1)],
        [(0,1,1),(0,2,2),(1,3,1),(1,4,2),(2,5,1)]]
fixtures=0
for edges in graphs:
    d,paths=graph_data(edges); n=len(d)
    labelings=[[i%2==0 for i in range(n)], [i<n//2 for i in range(n)]]
    for labels in labelings:
        out=optimize_tree(d,labels); fixtures+=1
        ca=[i for i in range(n) if labels[i]]; cb=[i for i in range(n) if not labels[i]]
        ha=set(ca); hb=set(cb)
        for i,j in combinations(ca,2): ha |= paths[i,j]
        for i,j in combinations(cb,2): hb |= paths[i,j]
        disjoint=not (ha&hb)
        check((out['score']=='infinity')==disjoint)
        if not disjoint:
            check(out['score']<=2-F(1,len(ca))-F(1,len(cb)))
        for u,v in combinations(range(n),2):
            t=[(d[u][i]+d[u][v]-d[v][i])/2 for i in range(n)]
            # Independently verify gate distances by graph path membership.
            for i in range(n):
                gate=min(paths[u,v],key=lambda x:d[i][x])
                check(t[i]==d[u][gate])
            grid=sorted(set(t+[d[u][v]*F(k,4) for k in range(5)]))
            for a,b in combinations(grid,2):
                N,D=fisher(clipped([t[i] for i in ca],a,b),clipped([t[i] for i in cb],a,b))
                if D and out['score']!='infinity': check(N/D<=out['score'])

# Duplicate observations, identically distributed labels and empty strict domain.
for coords,labels,expected in [([0,0,1,1],[True,True,False,False],'undefined'),
                            ([0,1,0,1],[True,True,False,False],'attained'),
                            ([0,1,3,4],[True,True,False,False],'unbounded'),
                            ([0,0],[True,False],'undefined')]:
    d=[[F(abs(x-y)) for y in coords] for x in coords]
    out=optimize_tree(d,labels)
    check(out['strict_status']==expected)
    if expected=='attained': check(out['score']==0 and out['D']>0)

# Explicit positive-scatter scores diverging near a separating bridge.
last=F(0)
for k in [2,4,8,16]:
    eps=F(1,k)
    N,D=fisher(clipped([0,1],1-eps,3),clipped([3,4],1-eps,3))
    check(D>0 and N/D>last and N/D>=8*k*k)
    last=N/D

# Invalid metrics are rejected rather than silently interpreted as trees.
try: validate_tree_metric([[F(0),F(1),F(3)],[F(1),F(0),F(1)],[F(3),F(1),F(0)]])
except ValueError: check(True)
else: check(False)
print(json.dumps({'exact_checks':checks,'metric_tree_fixtures':fixtures,'interior_optimum':'4/21','observed_endpoint_optimum':'1/6'},indent=2))
