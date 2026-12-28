"""Unrooted shapes, integer edge lists and quartet certificates. Leaves are nonnegative."""
from itertools import combinations,permutations
from collections import deque
from functools import cache


def adjacency(tree):
    graph={}
    for a,b in tree:
        graph.setdefault(a,[]).append(b)
        graph.setdefault(b,[]).append(a)
    return graph


def shape(tree):
    graph=adjacency(tree)
    def rooted(i,parent):
        if i>=0:return 'x'
        return '('+''.join(sorted(rooted(c,i) for c in graph[i] if c!=parent))+')'
    return min(rooted(i,None) for i in graph if i<0)


@cache
def hosts(n):
    if n==3:return (((-1,0),(-1,1),(-1,2)),)
    unique={}
    for tree in hosts(n-1):
        for i,(a,b) in enumerate(tree):
            t=tree[:i]+tree[i+1:]+((a,-n),(b,-n),(-n,n-1))
            unique.setdefault(shape(t),t)
    return tuple(unique.values())


def remove(tree,x):
    graph=adjacency(tree)
    u,=graph[x]
    a,b=(i for i in graph[u] if i!=x)
    return tuple((v,w) for v,w in tree if u not in (v,w))+((a,b),)


def profile(tree,n):
    graph=adjacency(tree)
    assert set(v for v in graph if v>=0)==set(range(n))
    assert all(len(adj)==(1 if v>=0 else 3) for v,adj in graph.items())
    assert len(tree)==len(graph)-1
    dist=[]
    for start in range(n):
        ds={start:0};q=deque([start])
        while q:
            v=q.popleft()
            for y in graph[v]:
                if y not in ds:
                    ds[y]=ds[v]+1;q.append(y)
        assert len(ds)==len(graph)
        dist.append(ds)
    result={}
    for a,b,c,d in combinations(range(n),4):
        scores=[dist[a][b]+dist[c][d],dist[a][c]+dist[b][d],dist[a][d]+dist[b][c]]
        assert scores.count(min(scores))==1
        result[(a,b,c,d)]=scores.index(min(scores))
    return result


def quartet_var(keys,a,b,c,d):
    v=tuple(sorted((a,b,c,d)))
    first=(a,b) if v[0] in (a,b) else (c,d)
    other=first[0] if first[1]==v[0] else first[1]
    return keys[v]+v.index(other)-1


def base_clauses(n):
    keys={q:3*i+1 for i,q in enumerate(combinations(range(n),4))}
    clauses=[]
    for base in keys.values():
        clauses.extend(([base,base+1,base+2],[-base,-base-1],[-base,-base-2],[-base-1,-base-2]))
    for y in combinations(range(n),5):
        local=set()
        for a,b,c,d,x in permutations(y):
            q=quartet_var(keys,a,b,c,d)
            r=quartet_var(keys,a,x,c,d)
            t=quartet_var(keys,a,b,c,x)
            local.add((-q,min(r,t),max(r,t)))
        clauses.extend(sorted(local))
    return keys,clauses


def avoidance(n,k,keys,h):
    return [[-(keys[q]+h[q]) for q in combinations(y,4)] for y in combinations(range(n),k)]


def dimacs(n,k,host):
    keys,base=base_clauses(n)
    clauses=base+avoidance(n,k,keys,profile(host,n))
    return f'p cnf {3*len(keys)} {len(clauses)}\n'+''.join(
        ' '.join(map(str,row))+' 0\n' for row in clauses)
