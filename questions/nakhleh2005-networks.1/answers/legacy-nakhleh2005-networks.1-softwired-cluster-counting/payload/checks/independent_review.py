"""Independent all-switching construction review.
The oracle includes the root cluster, so the compared formula adds one to the
paper's proper-cluster count. This script is separate from checks/verify.py.
"""
from itertools import combinations, product
from collections import defaultdict, deque

def construction(n, edges):
    adj = defaultdict(set)
    rho = ('root',)
    leaves = {('a',), ('b',)} | {('x', i) for i in range(n)} | {('y', e) for e in range(len(edges))}
    retics = [('v', i) for i in range(n)] + [('e', e) for e in range(len(edges))]
    def arc(u, v):
        adj[u].add(v)
        adj[v]
    for side, anchor in [('L', ('a',)), ('R', ('b',))]:
        arc(rho, (side, 0) if n else anchor)
        for i in range(n):
            arc((side,i), ('v',i))
            arc((side,i), (side,i+1) if i+1<n else anchor)
    for i in range(n):
        inc = [e for e, uv in enumerate(edges) if i in uv]
        arc(('v',i), ('p',i,0) if inc else ('x',i))
        for j,e in enumerate(inc):
            arc(('p',i,j), ('e',e))
            arc(('p',i,j), ('p',i,j+1) if j+1<len(inc) else ('x',i))
    for e in range(len(edges)):
        arc(('e',e), ('y',e))
    parents = defaultdict(list)
    for u,vs in adj.items():
        for v in vs: parents[v].append(u)
    indeg = {v:len(parents[v]) for v in adj}
    q=deque(v for v in adj if indeg[v]==0)
    order=[]
    while q:
        u=q.popleft();order.append(u)
        for v in adj[u]:
            indeg[v]-=1
            if indeg[v]==0:q.append(v)
    assert len(order)==len(adj)
    rs=set(retics)
    for u in adj:
        assert (len(parents[u]),len(adj[u])) == ((0,2) if u==rho else (1,0) if u in leaves else (2,1) if u in rs else (1,2))
        assert not adj[u] or any(v not in rs for v in adj[u])
        for v in adj[u]:
            seen=set();todo=list(adj[u]-{v})
            while todo:
                w=todo.pop()
                if w not in seen:
                    seen.add(w);todo.extend(adj[w])
            assert v not in seen
    clusters=set()
    for choices in product((0,1),repeat=len(retics)):
        keep={v:parents[v][c] for v,c in zip(retics,choices)}
        des={}
        for u in reversed(order):
            des[u]=frozenset({u}) if u in leaves else frozenset().union(*(des[v] for v in adj[u] if v not in keep or keep[v]==u))
            assert des[u]
        clusters.update(des.values())
    return len(clusters), len(adj)

def formula(n,edges):
    z=sum(2**sum(a[u]!=a[v] for u,v in edges) for a in product((0,1),repeat=n))
    return 2*z+sum(2**sum(i in uv for uv in edges) for i in range(n))+len(edges)+1

cases=0
for n in range(5):
    possible=list(combinations(range(n),2))
    for bits in product((0,1),repeat=len(possible)):
        edges=[e for e,b in zip(possible,bits) if b]
        actual,vertices=construction(n,edges)
        assert actual==formula(n,edges),(n,edges,actual,formula(n,edges))
        assert vertices==4*n+4*len(edges)+3
        cases+=1
for n,edges in [(2,[(0,1)]*3),(3,[(0,1)]*2+[(1,2)]*2),(3,[(0,1)]*2+[(0,2),(1,2)]),(4,[(1,2)]*3)]:
    actual,_=construction(n,edges)
    assert actual==formula(n,edges)
    cases+=1
print(f'Independent review: {cases} graph/multigraph constructions agree; binary degrees, tree-child condition, acyclicity and no shortcuts checked.')
