from collections import defaultdict
from itertools import combinations, product
from math import prod
from random import Random

def matrices(n):
    rng = Random(721+n)
    for trial in range(24):
        N = 2*n-1
        adj = [[] for _ in range(N)]
        for v in range(1,N):
            u = rng.randrange(v); w = rng.randrange(1,5)
            adj[u].append((v,w)); adj[v].append((u,w))
        labels = rng.sample(range(N),n)
        d = []
        for x in labels:
            row = {x:0}; todo = [x]
            for u in todo:
                for v,w in adj[u]:
                    if v not in row:
                        row[v] = row[u]+w; todo.append(v)
            d.append([row[y] for y in labels])
        yield d
    for w in [list(range(1,n+1)),[1]*n,[1+(i%2) for i in range(n)]]:
        yield [[0 if i==j else w[i]+w[j] for j in range(n)] for i in range(n)]

def tree_edges(seq,n):
    deg=[1]*n
    for x in seq: deg[x]+=1
    edges=set()
    for x in seq:
        y=deg.index(1); edges.add(tuple(sorted((x,y))))
        deg[x]-=1; deg[y]-=1
    edges.add(tuple(i for i in range(n) if deg[i]==1))
    return edges

def check(d):
    n=len(d); pairs=list(combinations(range(n),2))
    best=None; count=0; union=set(); intersection=set(pairs)
    for seq in product(range(n), repeat=n-2):
        E=tree_edges(seq,n); w=sum(d[i][j] for i,j in E)
        if best is None or w<best:
            best=w; count=1; union=E.copy(); intersection=E.copy()
        elif w==best:
            count+=1; union |= E; intersection &= E
    possible=set(); forced=set(); contacts=defaultdict(list)
    for i,j in pairs:
        w=d[i][j]
        if all(max(d[i][z],d[j][z])>=w for z in range(n)):
            possible.add((i,j))
            key=(w,tuple(2*max(d[i][z],d[j][z])-w for z in range(n)))
            contacts[key].append((i,j))
        if all(max(d[i][z],d[j][z])>w for z in range(n) if z not in (i,j)):
            forced.add((i,j))
    assert possible==union and forced==intersection
    number=1; mass=0; cost=0
    for (w,profile), E in contacts.items():
        active={i for i,x in enumerate(profile) if x==w}
        groups=[]
        while active:
            x=min(active); g={y for y in active if d[x][y]<w}
            assert g and all(d[i][j]<w for i,j in product(g,repeat=2))
            groups.append(g); active-=g
        cross={tuple(sorted((i,j))) for a,b in combinations(groups,2) for i,j in product(a,b)}
        assert cross==set(E)
        k=len(groups); sizes=list(map(len,groups)); assert k>=2
        number*=prod(sizes)*sum(sizes)**(k-2)
        mass+=k-1; cost+=w*(k-1)
    assert number==count and mass==n-1 and cost==best
    return n**(n-2)

if __name__=='__main__':
    cases=trees=0
    for n in range(2,8):
        for d in matrices(n):
            trees+=check(d); cases+=1
    print(f'{cases} tree metrics; {trees} labelled spanning trees; all checks passed')
