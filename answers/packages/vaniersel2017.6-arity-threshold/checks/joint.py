"""Cross-check extension codes, simultaneous constructions and block levels."""
from collections import Counter, defaultdict
from graphlib import TopologicalSorter
from itertools import combinations, product
from assembly import assemble, geometry, index, minimum
from level_one import networks, restrict
from restrict import graph, canonical, restricted_graph


def blocks(raw):
    root,adj,labels = raw
    indeg = Counter(v for a in adj for v in adj[a])
    assert len(set(labels.values()))==len(labels)
    assert set(labels)=={u for u in adj if not adj[u]}
    assert len(list(TopologicalSorter(adj).static_order()))==len(adj)
    assert (indeg[root],len(adj[root]))==(0,2)
    for u in adj.keys()-{root}:
        assert (indeg[u],len(adj[u])) in {(1,0),(1,2),(2,1)}
    assert restricted_graph(raw,set(labels.values()))[:2]==(root,adj)
    undirected = {u:set(adj[u]) for u in adj}
    for u in adj:
        for v in adj[u]:
            undirected[v].add(u)
    seen,low,stack,parts = {},{ },[],[]
    def visit(u,parent):
        seen[u] = low[u] = len(seen)
        for v in undirected[u]:
            if v==parent:
                continue
            if v in seen:
                low[u] = min(low[u],seen[v])
                if seen[v]<seen[u]:
                    stack.append((u,v))
                continue
            stack.append((u,v))
            visit(v,u)
            low[u] = min(low[u],low[v])
            if low[v]>=seen[u]:
                block = set()
                while True:
                    edge = stack.pop()
                    block.update(edge)
                    if edge==(u,v):
                        break
                if len(block)>2:
                    parts.append(block)
    visit(root,None)
    assert set(seen)==set(adj) and not stack
    return max((sum(indeg[v]==2 for v in part) for part in parts),default=0)


def check(geo,x,observations):
    raw = assemble(geo,observations)
    assert blocks(raw)==minimum(geo,observations.values())
    assert canonical(restricted_graph(raw,x))==canonical(geo[0])
    for name,req in observations.items():
        assert canonical(restricted_graph(raw,x|{name}))==canonical(assemble(geo,{name:req}))


def core(m):
    x = frozenset('cdef'[:m])
    singles = defaultdict(dict)
    for t in networks(x|{'a'}):
        singles[restrict(t,x)][canonical(graph(t))] = t
    pairs = defaultdict(set)
    if m<=3:
        for t in networks(x|{'a','b'}):
            a,b = restrict(t,x|{'a'}),restrict(t,x|{'b'})
            pairs[restrict(t,x)].add((canonical(graph(a)),canonical(graph(b))))
    for c in networks(x):
        geo = geometry(c)
        table = index(geo,'a')
        assert set(table)==set(singles[c])
        if m<=3:
            u = index(geo,'b')
            predicted = {(a,b) for a,b in product(table,u) if minimum(geo,[table[a],u[b]])<=1}
            assert predicted==pairs[c]
            for p,q in product(table.values(),repeat=2):
                check(geo,x,{'a':p,'b':q})
        if m==2:
            assert len(table)==12
        if m<=3 or blocks(geo[0])==0:
            all_requests = {str(i):p for i,p in enumerate(geo[2])}
            check(geo,x,all_requests)
            if not blocks(geo[0]):
                assert minimum(geo,all_requests.values())==2*m*m-m-3
    print('Extensions verified for core order',m,flush=True)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run Python with assertions enabled')
    for m in (2,3,4):
        core(m)
