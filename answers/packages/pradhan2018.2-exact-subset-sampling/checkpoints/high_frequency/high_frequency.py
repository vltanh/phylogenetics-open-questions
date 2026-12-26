"""Exact counting and rejection-free sampling for high-frequency PPM."""
from collections import defaultdict
from fractions import Fraction
from math import factorial
from random import Random
from heapq import heappush, heappop

def analyze(rows, root=0):
    f = [tuple(Fraction(x) for x in row) for row in rows]
    if not f or not f[0] or any(len(x)!=len(f[0]) for x in f):
        raise ValueError("nonempty rectangular matrix required")
    if root not in range(len(f)) or any(x<0 or x>1 for r in f for x in r):
        raise ValueError("invalid root or frequency")
    pos = [i for i,r in enumerate(f) if any(x>0 for x in r)]
    if root not in pos or any(x<=Fraction(1,2) for i in pos for x in f[i]):
        raise ValueError("positive profiles must exceed 1/2 in every sample")
    zero = [i for i in range(len(f)) if i not in pos]
    byprofile = defaultdict(list)
    for i in pos: byprofile[f[i]].append(i)
    profiles = sorted(byprofile, key=lambda p:(-sum(p),p))
    if f[root]!=profiles[0] or any(any(x<y for x,y in zip(u,v))
                                    for u,v in zip(profiles,profiles[1:])):
        return dict(feasible=False,count=0)
    groups = [sorted(byprofile[p]) for p in profiles]
    groups[0].remove(root)
    groups[0].insert(0,root)
    count = factorial(len(groups[0])-1)
    for g in groups[1:]: count*=factorial(len(g))
    q,z = len(pos),len(zero)
    count*=q*(q+z)**(z-1) if z else 1
    return dict(feasible=True,count=count,groups=groups,zero=zero)

def sample(rows, root=0, rng=None):
    rng=Random() if rng is None else rng
    d=analyze(rows,root)
    if not d["feasible"]: raise ValueError("infeasible")
    groups=[g[:] for g in d["groups"]]
    tail=groups[0][1:]
    rng.shuffle(tail)
    positive=[groups[0][0]]+tail
    for g in groups[1:]:
        rng.shuffle(g)
        positive+=g
    parent={positive[i]:positive[i-1] for i in range(1,len(positive))}
    zero=d["zero"]
    q,z=len(positive),len(zero)
    if not z: return parent
    star=-1
    labels=[star]+zero
    code=[]
    for _ in range(z-1):
        ticket=rng.randrange(q+z)
        code.append(star if ticket<q else zero[ticket-q])
    degree={v:1 for v in labels}
    for v in code: degree[v]+=1
    heap=[]
    for v in labels:
        if degree[v]==1: heappush(heap,v)
    edges=[]
    for v in code:
        u=heappop(heap)
        edges.append((u,v))
        degree[u]-=1
        degree[v]-=1
        if degree[v]==1: heappush(heap,v)
    rem=[v for v in labels if degree[v]==1]
    assert len(rem)==2
    edges.append(tuple(rem))
    adj={v:[] for v in labels}
    for u,v in edges:
        adj[u].append(v)
        adj[v].append(u)
    seen={star}
    stack=[star]
    while stack:
        u=stack.pop()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
                parent[v]=positive[rng.randrange(q)] if u==star else u
    return parent

def validate(rows,root,parent):
    f=[tuple(Fraction(x) for x in row) for row in rows]
    n=len(f)
    if set(parent)!=set(range(n))-{root}: return False
    for x in parent:
        p=parent[x]
        if p not in range(n) or p==x: return False
        if any(a<b for a,b in zip(f[p],f[x])):return False
    for x in range(n):
        v=x
        seen=set()
        while v!=root:
            if v in seen or v not in parent:return False
            seen.add(v)
            v=parent[v]
    for v in range(n):
        kids=[x for x,p in parent.items() if p==v]
        if any(sum(f[x][s] for x in kids)>f[v][s] for s in range(len(f[0]))):
            return False
    return True
