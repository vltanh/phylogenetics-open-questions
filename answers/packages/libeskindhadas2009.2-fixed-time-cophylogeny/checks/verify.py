#!/usr/bin/env python3
"""Literal event-map checks, independent of the colour proof.

No external packages. The CSP solver uses the graph, times and source event rules,
not a colouring oracle. It counts association maps rather than path descriptions.
"""
from collections import defaultdict
from itertools import combinations, product
import json

HOST_ARCS = [
    ('d','r'), ('r','a'), ('r','u'), ('u','b'), ('u','c'),
    ('a','c0'), ('a','c1'), ('b','c0'), ('b','c2'),
    ('c','c1'), ('c','c2'), ('c0','z'), ('c1','z'),
    ('c2','w'), ('z','w'), ('w','h')]

def build(n, edges):
    """General min-degree-two construction, with binary merger combs."""
    edges = list(edges)
    m = len(edges)
    inc = [[] for _ in range(n)]
    for e,(u,v) in enumerate(edges):
        assert u != v and 0 <= u < n and 0 <= v < n
        inc[u].append((e,0)); inc[v].append((e,1))
    assert m >= 2 and min(map(len,inc)) >= 2
    D = max(map(len,inc))
    ht = dict(d=1,r=m+1,u=m+2,a=m+3,b=m+3,c=m+3,
              c0=m+4,c1=m+4,c2=m+4,z=m+D+5,w=m+D+6,h=m+D+7)
    pa = []; pt = {}; tips = []
    for i in range(m-1):
        p = ('s',i); pt[p]=i+2
        pa += [(p,('e',i)),(p,('s',i+1) if i+1<m-1 else ('e',m-1))]
    for e in range(m): pt[('e',e)] = m+3
    for v, ports in enumerate(inc):
        for j in range(len(ports)-1):
            p=('v',v,j); pt[p]=m+5+j
            q=('v',v,j+1) if j+1<len(ports)-1 else ('l',v)
            pa.append((p,q))
        for j,(e,side) in enumerate(ports):
            pa.append((('e',e),('v',v,max(0,j-1))))
        p=('l',v); pt[p]=ht['h']; tips.append(p)
    H=(HOST_ARCS,ht,['h']); P=(pa,pt,tips)
    check_network(H, stem=True); check_network(P, stem=False)
    assert max(ht.values()) <= len(ht)+len(pt)
    assert len(ht)==12 and sum(len([a for a,b in HOST_ARCS if b==v])==2 for v in ht)==5
    return H,P

def check_network(net, stem):
    arcs,times,tips=net
    assert len(arcs)==len(set(arcs))
    ind=defaultdict(int); out=defaultdict(int)
    for a,b in arcs:
        assert times[a]<times[b]; out[a]+=1; ind[b]+=1
    roots=[v for v in times if ind[v]==0]
    assert len(roots)==1
    assert out[roots[0]] == (1 if stem else 2)
    for v in times:
        if v in roots: continue
        assert (ind[v],out[v]) in [(1,2),(2,1),(1,0)]
    assert set(tips)=={v for v in times if out[v]==0}
    assert len(set(times[v] for v in tips))==1

def factors(H,P):
    ha,ht,_=H; pa,pt,tips=P
    ho=defaultdict(list); po=defaultdict(list)
    for a,b in ha: ho[a].append((a,b))
    for a,b in pa: po[a].append(b)
    reach={v:{v} for v in ht}
    for v in sorted(ht,key=ht.get,reverse=True):
        for _,w in ho[v]: reach[v] |= reach[w]
    domains={p:tuple(e for e in ha if ht[e[0]]<t<=ht[e[1]]) for p,t in pt.items()}
    for p in tips: domains[p]=(('w','h'),)
    def desc(e,f): return e==f or f[0] in reach[e[1]]
    def local(p,e,child_edges):
        if pt[p]==ht[e[1]]:
            if len(ho[e[1]])<len(child_edges): return False
            # Distinct first host arcs, followed by actual directed paths.
            return any(len(set(first))==len(first) and
                       all(f==g or g[0] in reach[f[1]] for f,g in zip(first,child_edges))
                       for first in product(ho[e[1]],repeat=len(child_edges)))
        # A duplication must retain at least one descendant child. A switched
        # child additionally needs a contemporaneous landing lineage.
        if not any(desc(e,f) for f in child_edges): return False
        live=[f for f in ha if ht[f[0]]<pt[p]<=ht[f[1]]]
        return all(desc(e,g) or any(desc(f,g) for f in live) for g in child_edges)
    fs=[]
    for p,ch in po.items():
        scope=(p,*ch)
        rows=[vals for vals in product(*(domains[v] for v in scope)) if local(p,vals[0],vals[1:])]
        fs.append((scope,rows))
    return domains,fs

def count_maps(H,P,limit=None):
    domains,fs=factors(H,P)
    def solve(ds):
        ds={v:set(s) for v,s in ds.items()}
        while True:
            changed=False
            for scope,rows in fs:
                rs=[r for r in rows if all(x in ds[v] for v,x in zip(scope,r))]
                if not rs:return 0
                for j,v in enumerate(scope):
                    s=ds[v]&{r[j] for r in rs}
                    if not s:return 0
                    if s!=ds[v]:ds[v]=s;changed=True
            if not changed:break
        opts=[v for v in ds if len(ds[v])>1]
        if not opts:return 1
        v=min(opts,key=lambda v:len(ds[v])); total=0
        for x in ds[v]:
            d={w:set(s) for w,s in ds.items()};d[v]={x}; total+=solve(d)
            if limit is not None and total>=limit:return total
        return total
    return solve(domains)

def count_colours(n,edges):
    return sum(all(c[u]!=c[v] for u,v in edges) for c in product(range(3),repeat=n))

def main():
    cases=0; maps=0
    for n in range(3,6):
        possible=list(combinations(range(n),2))
        for mask in range(1<<len(possible)):
            es=[e for i,e in enumerate(possible) if mask>>i&1]
            deg=[sum(v in e for e in es) for v in range(n)]
            if min(deg)<2:continue
            H,P=build(n,es)
            a=count_maps(H,P);b=count_colours(n,es)
            assert a==b,(n,es,a,b)
            cases+=1;maps+=a
    # Additional graph families exercise arbitrarily long merger chains.
    extra=[]
    for n in range(6,10):
        cycle=[(i,(i+1)%n) for i in range(n)]
        H,P=build(n,cycle);a=count_maps(H,P);b=count_colours(n,cycle)
        assert a==b;extra.append([n,'cycle',a])
        wheel=[(0,i) for i in range(1,n)]+[(i,1+(i%(n-1))) for i in range(1,n)]
        H,P=build(n,wheel);a=count_maps(H,P);b=count_colours(n,wheel)
        assert a==b;extra.append([n,'wheel',a])
    print(json.dumps({'exhaustive_min_degree_two_graphs':cases,'association_maps':maps,
                      'extra_families':extra,'host_vertices':12,'host_reticulations':5},indent=2))

if __name__=='__main__':main()
