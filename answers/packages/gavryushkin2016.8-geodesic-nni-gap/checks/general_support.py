"""Exact common-support probes: direct forest reconstruction, no apartment code import."""
from fractions import Fraction as Q
from itertools import combinations
from random import Random
from gap import fork,clades,neighbors,rational_fixture


def components(n,edges,weights,threshold=None):
    parent=list(range(n))
    def find(v):
        while parent[v]!=v:
            parent[v]=parent[parent[v]];v=parent[v]
        return v
    for e,(u,v) in enumerate(edges):
        if threshold is None or weights[e]<threshold:
            x,y=find(u),find(v)
            if x!=y:parent[x]=y
    return [find(v) for v in range(n)]


def reconstruct(n,edges,h):
    assert len(edges)==n-1 and len(set(h))==n-1
    parent=list(range(n));trees=list(range(n))
    def find(v):
        while parent[v]!=v:
            parent[v]=parent[parent[v]];v=parent[v]
        return v
    for e in sorted(range(n-1),key=lambda e:h[e]):
        u,v=edges[e];x,y=find(u),find(v)
        assert x!=y
        parent[x]=y;trees[y]=fork(trees[x],trees[y])
    assert len({find(i) for i in range(n)})==1
    return trees[find(0)]


def crossings(a,b):
    out=[]
    for i,j in combinations(range(len(a)),2):
        da,db=a[i]-a[j],b[i]-b[j]
        if da*db<0:out.append((da/(da-db),i,j))
    return sorted(out)


def inspect(n,edges,a,b):
    events=crossings(a,b)
    assert len({e[0] for e in events})==len(events)
    A,B=reconstruct(n,edges,a),reconstruct(n,edges,b)
    shared=clades(A)&clades(B)
    H=shared|{frozenset([v]) for v in range(n)}
    groups={C:[] for C in shared};child_count={}
    for e,uv in enumerate(edges):
        C=min((C for C in shared if set(uv)<=C),key=len)
        groups[C].append(e)
    for C in shared:
        children=[D for D in H if D<C and not any(D<E<C for E in H)]
        assert set().union(*children)==set(C)
        assert all(not(X&Y) for X,Y in combinations(children,2))
        assert len(groups[C])==len(children)-1
        child_count[C]=len(children)
        internal=[e for e,uv in enumerate(edges) if set(uv)<=C]
        boundary=[e for e,(u,v) in enumerate(edges) if (u in C)!=(v in C)]
        assert len(internal)==len(C)-1
        assert all(h[e]<h[f] for h in [a,b] for e in internal for f in boundary)
    group_of={e:C for C,es in groups.items() for e in es}
    r=len(clades(A)-clades(B))
    assert r==sum(k-2 for k in child_count.values())
    times=[Q(0)]+[e[0] for e in events]+[Q(1)]
    states=[]
    for s,t in zip(times,times[1:]):
        u=(s+t)/2;h=[(1-u)*x+u*y for x,y in zip(a,b)]
        T=reconstruct(n,edges,h)
        assert shared<=clades(T)
        states.append(T)
    genuine=rank_only=0
    for (s,e,f),U,V in zip(events,states,states[1:]):
        h=[(1-s)*x+s*y for x,y in zip(a,b)]
        assert h[e]==h[f]
        comp=components(n,edges,h,h[e])
        ce={comp[v] for v in edges[e]};cf={comp[v] for v in edges[f]}
        assert len(ce)==len(cf)==2 and len(ce&cf)<=1
        changed=U!=V
        assert changed==bool(ce&cf)
        if changed:
            assert len(clades(U)-clades(V))==len(clades(V)-clades(U))==1
            assert V in neighbors(U)
            assert group_of[e]==group_of[f]
            genuine+=1
        else:rank_only+=1
        if group_of[e]!=group_of[f]:assert not(ce&cf)
        for C in shared:
            internal=[z for z,uv in enumerate(edges) if set(uv)<=C]
            boundary=[z for z,(u,v) in enumerate(edges) if (u in C)!=(v in C)]
            assert all(h[z]<h[w] for z in internal for w in boundary)
    pairs=sum(len(es)*(len(es)-1)//2 for es in groups.values())
    assert genuine<=pairs<=r*(r+1)//2
    if r==0:assert genuine==0 and A==B
    else:assert 2*genuine<=r*(r+1) and r+1<=n-1
    return genuine,rank_only,int(r==0)


def run():
    rng=Random(20261129)
    total=genuine=rank_only=same_topology=0
    for n in range(3,10):
        for case in range(100):
            if case==0:
                edges=[(0,v) for v in range(1,n)];a,b=rational_fixture(n)
            elif case==1 and n>=4:
                edges=[(v,v+1) for v in range(n-1)]
                a=list(map(Q,[1]+list(range(11,11+n-3))+[2]));b=a.copy();b[0],b[-1]=b[-1],b[0]
            else:
                edges=[(rng.randrange(v),v) for v in range(1,n)]
                while True:
                    a=list(map(Q,rng.sample(range(1,100001),n-1)))
                    b=list(map(Q,rng.sample(range(1,100001),n-1)))
                    ev=crossings(a,b)
                    if len({e[0] for e in ev})==len(ev):break
            g,q,z=inspect(n,edges,a,b)
            total+=1;genuine+=g;rank_only+=q;same_topology+=z
    return {'support_pairs':total,'genuine_nni_events':genuine,'rank_only_events':rank_only,
            'same_topology_cases':same_topology,'status':'PASS'}

if __name__=='__main__':
    import json
    print(json.dumps(run(),indent=2))
