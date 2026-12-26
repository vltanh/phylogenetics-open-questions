#!/usr/bin/env python3
"""Independent exact replay of every minimum-color choice on selected instances."""
from functools import lru_cache

def instance(k,p):
    leaves=[(i,j,b) for i in range(k) for j in range(-1,p) for b in (0,1)]
    index={x:i for i,x in enumerate(leaves)}
    R=set()
    def put(x,y,z):
        x,y,z=index[x],index[y],index[z]
        R.add((min(x,y),max(x,y),z))
    for i in range(k):
        for h in range(k):
            if i==h: continue
            put((i,-1,0),(i,-1,1),(h,-1,0))
            cargo=[(i,j,b) for j in range(p) for b in (0,1)]
            for a,x in enumerate(cargo):
                for y in cargo[a+1:]: put(x,y,(h,-1,0))
        for j in range(p):
            for l in range(p):
                if j!=l: put((i,j,0),(i,j,1),(i,l,0))
    return leaves,R

def minimum_colorings(adj):
    n=len(adj)
    order=sorted(range(n),key=lambda v:-len(adj[v]))
    for q in range(1,n+1):
        out=[]; colors=[-1]*n
        def visit(pos,used):
            if pos==n:
                out.append(tuple(colors));return
            v=order[pos]
            for c in range(min(q,used+1)):
                if all(colors[w]!=c for w in adj[v]):
                    colors[v]=c;visit(pos+1,max(used,c+1));colors[v]=-1
        visit(0,0)
        if out: return q,out
    raise AssertionError('uncolorable graph')

def costs(n,R):
    @lru_cache(None)
    def visit(U):
        if len(U)<=1: return 0,0
        S=set(U); Q=[t for t in R if set(t)<=S]
        if not Q:return 1,1
        parent={x:x for x in U}
        def find(x):
            while parent[x]!=x:parent[x]=parent[parent[x]];x=parent[x]
            return x
        for x,y,z in Q:parent[find(x)]=find(y)
        blocks={}
        for x in U:blocks.setdefault(find(x),[]).append(x)
        blocks=list(blocks.values()); bi={x:i for i,B in enumerate(blocks) for x in B}
        adj=[set() for _ in blocks]
        for x,y,z in Q:
            a,b=bi[x],bi[z]
            if a!=b:adj[a].add(b);adj[b].add(a)
        q,cols=minimum_colorings(adj)
        assert q>=2
        best,worst=10**9,0
        for c in cols:
            child=[tuple(sorted(x for b,B in enumerate(blocks) if c[b]==j for x in B)) for j in range(q)]
            sums=[visit(V) for V in child]
            best=min(best,1+sum(a for a,b in sums));worst=max(worst,1+sum(b for a,b in sums))
        return best,worst
    return visit(tuple(range(n)))

def verify(k,p):
    leaves,R=instance(k,p);n=len(leaves)
    H=[frozenset(range(n)),frozenset(i for i,x in enumerate(leaves) if x[1]>=0)]
    H += [frozenset(v for v,x in enumerate(leaves) if x[0]==i and x[1]==-1) for i in range(k)]
    H += [frozenset(v for v,x in enumerate(leaves) if x[1]==j) for j in range(p)]
    H=set(H)
    assert len(H)==k+p+2
    assert all(len(C)>=2 for C in H)
    assert all(C<=D or D<=C or C.isdisjoint(D) for C in H for D in H)
    assert all(any(x in C and y in C and z not in C for C in H) for x,y,z in R)
    lo,hi=costs(n,R);expected=1+k*(p+1)
    assert lo==hi==expected,(k,p,lo,hi,expected)
    assert n==2*k*(p+1)
    print(f'k={k} p={p}: leaves={n}; triplets={len(R)}; all execution costs={lo}; feasible={len(H)}')

if __name__=='__main__':
    for k,p in [(2,2),(2,3),(3,2),(3,3),(4,4),(6,6)]:verify(k,p)
