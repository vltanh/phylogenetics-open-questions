#!/usr/bin/env python3
"""Independent exact checks; finite checks supplement the general paper proof."""
from fractions import Fraction as Q
from itertools import combinations
import json
import random
from pathlib import Path
from rooting import root_tree,root_graph,feasible_interval

rng=random.Random(199502)

def oracle(edges,edge,x,R):
    g,root=root_graph(edges,edge,x); par={root:None}; order=[root]
    for u in order:
        for v,l in g[u]:
            if v!=par[u]: par[v]=u; order.append(v)
    intervals={}
    for u in reversed(order):
        kids=[(v,l) for v,l in g[u] if v!=par[u]]
        if not kids: intervals[u]=(Q(0),Q(0));continue
        if any(intervals[v] is None for v,_ in kids):intervals[u]=None;continue
        lo=max(intervals[v][0]+l/R for v,l in kids)
        hi=min(intervals[v][1]+l for v,l in kids)
        intervals[u]=(lo,hi) if lo<=hi else None
    return intervals[root]

def random_tree(n):
    if n==2:return [(0,1,Q(rng.randrange(1,20),rng.randrange(1,6)))]
    es=[(0,n,Q(1)),(1,n,Q(1)),(2,n,Q(1))]; nxt=n+1
    for leaf in range(3,n):
        if rng.randrange(3)==0:
            es.append((rng.choice([u for u in range(n,nxt)]),leaf,Q(1)))
        else:
            i=rng.randrange(len(es));u,v,_=es.pop(i)
            es.extend([(u,nxt,Q(1)),(v,nxt,Q(1)),(leaf,nxt,Q(1))]);nxt+=1
    return [(u,v,Q(rng.randrange(1,20),rng.randrange(1,6))) for u,v,_ in es]

counts={'trees':0,'edges':0,'root_interval_checks':0,'date_witnesses':0,'optimality_grid_checks':0}
for k in range(90):
    es=random_tree(2+k%14);best,rr=root_tree(es);counts['trees']+=1;counts['edges']+=len(rr)
    assert oracle(es,best['edge'],best['offset'],best['rate']) is not None
    counts['date_witnesses']+=1
    for r in rr:
        assert oracle(es,r['edge'],r['offset'],r['rate']) is not None
        counts['date_witnesses']+=1
        for j in range(17):
            x=r['length']*Q(j,16)
            # A strict smaller rate cannot be feasible anywhere on this edge.
            below=max(Q(1),r['rate']-Q(1,100))
            if below<r['rate']:assert oracle(es,r['edge'],x,below) is None
            counts['optimality_grid_checks']+=1
        for R in set([Q(1),Q(3,2),Q(2),r['rate'],r['rate']+Q(1,7),2*r['rate']]):
            interval=feasible_interval(r['length'],r['left'],r['right'],R)
            positions=[r['length']*Q(j,12) for j in range(13)]
            if interval:
                lo,hi=interval;positions +=[lo,hi,(lo+hi)/2]
                if lo>0:positions.append(lo/2)
                if hi<r['length']:positions.append((hi+r['length'])/2)
            for x in positions:
                pred=interval is not None and interval[0]<=x<=interval[1]
                assert pred==(oracle(es,r['edge'],x,R) is not None),(r,R,x,interval)
                counts['root_interval_checks']+=1

# Literal multifurcation example in the paper.
example=json.loads((Path(__file__).with_name('example.json')).read_text())
best,rr=root_tree(example['edges'])
assert best['rate']==3
assert best['edge']==('v','u') and best['offset']==Q(1,2)

# The stopped padding route: strict metric and rational LP certificates.
es=[(0,6),(1,6),(6,7),(2,7),(7,8),(3,8),(8,9),(4,9),(5,9)]
pairs=list(combinations(range(6),2)); vals=[3,2,8,7,8,1,10,10,10,10,9,10,1,0,1]
d={p:Q(v)+Q(1,10) for p,v in zip(pairs,vals)}
for i,j in pairs:
    assert d[i,j]>0
    for z in range(6):
        if z not in (i,j):assert d[i,j]<=d[tuple(sorted([i,z]))]+d[tuple(sorted([j,z]))]
g={i:[] for i in range(10)}
for k,(u,v) in enumerate(es):g[u].append((v,k));g[v].append((u,k))
A=[]
for i,j in pairs:
    stack=[(i,-1,[])];path=None
    while stack:
        u,p,ps=stack.pop()
        if u==j:path=ps;break
        stack.extend((v,u,ps+[k]) for v,k in g[u] if v!=p)
    A.append([Q(k in path) for k in range(9)])
q=[Q(x) for x in ['11/20','31/20','0','11/20','8','11/20','0','-9/20','11/20']]
assert max(abs(sum(a*x for a,x in zip(row,q))-d[p]) for row,p in zip(A,pairs))==1
U=[row+[-Q(1)] for row in A]+[[-a for a in row]+[-Q(1)] for row in A]
b=[d[p] for p in pairs]+[-d[p] for p in pairs]
primal=[Q(x) for x in ['2/5','8/5','0','3/5','39/5','3/5','0','0','3/5','11/10']]
dual=[Q(0)]*30
for i,s in [(3,'-2/9'),(5,'-2/9'),(13,'-1/9'),(15,'-2/9'),(24,'-1/9'),(26,'-1/9')]:dual[i]=Q(s)
assert all(x>=0 for x in primal) and all(y<=0 for y in dual)
assert all(sum(a*x for a,x in zip(row,primal))<=z for row,z in zip(U,b))
assert all(sum(U[i][j]*dual[i] for i in range(30))<=(1 if j==9 else 0) for j in range(10))
assert sum(z*y for z,y in zip(b,dual))==primal[-1]==Q(11,10)
counts['rejected_route_exact_primal_dual_certificates']=1
counts['status']='passed'
print(json.dumps(counts,indent=2))
(Path(__file__).with_name('verification.json')).write_text(json.dumps(counts,indent=2)+'\n')
