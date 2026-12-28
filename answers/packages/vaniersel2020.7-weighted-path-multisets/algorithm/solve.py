"""Exact path-multiset optimization for explicitly listed rational data."""
from fractions import Fraction as Q
from itertools import combinations,permutations,product
from math import lcm
import json
import sys
from topologies import candidates


def paths(graph,pair):
    edges=graph['edges']; start,end=pair
    adj={}
    for i,(u,v) in enumerate(edges):
        adj.setdefault(u,[]).append((v,i))
        adj.setdefault(v,[]).append((u,i))
    stack=[(start,{start},())]
    while stack:
        v,seen,used=stack.pop()
        if v==end:
            yield tuple(int(i in used) for i in range(len(edges)))
            continue
        for w,i in adj[v]:
            if w not in seen:
                stack.append((w,seen|{w},used+(i,)))


def echelon(matrix,pivot_columns):
    a=[list(map(Q,row)) for row in matrix]
    piv=[]
    for col in range(pivot_columns):
        i=len(piv)
        j=next((j for j in range(i,len(a)) if a[j][col]),None)
        if j is None:
            continue
        a[i],a[j]=a[j],a[i]
        c=a[i][col]
        a[i]=[v/c for v in a[i]]
        for j in range(len(a)):
            if j!=i and a[j][col]:
                c=a[j][col]
                a[j]=[x-c*y for x,y in zip(a[j],a[i])]
        piv.append(col)
    return piv,a


def basis_maps(A):
    """Precompute exact inverses for the candidate topology's independent columns."""
    rows,_=echelon(zip(*A),len(A))
    rank=len(rows);m=len(A[0])
    for cols in combinations(range(m),rank):
        flat=[[A[i][j] for j in cols]+[int(k==z) for k in range(rank)] for z,i in enumerate(rows)]
        piv,mat=echelon(flat,rank)
        if len(piv)!=rank:
            continue
        inv=[line[rank:] for line in mat]
        den=lcm(*(v.denominator for line in inv for v in line))
        num=[[int(v*den) for v in line] for line in inv]
        yield rows,cols,num,den


def cells(A,maps,y):
    """Vertices of the bounded nonnegative solution polytope."""
    m=len(A[0]); found=set()
    for rows,cols,num,den in maps:
        t=[y[i] for i in rows];w=[0]*m
        for j,row in zip(cols,num):
            w[j]=sum(a*b for a,b in zip(row,t))
        if min(w)<0:
            continue
        if all(sum(v for c,v in zip(row,w) if c)==den*b for row,b in zip(A,y)):
            found.add(tuple(Q(v,den) for v in w))
    return found


def cover(vertices,m):
    return all(any(v[i]>0 for v in vertices) for i in range(m))


def distinct_orders(v):
    """Multiset permutations generated without repeating identical occurrences."""
    from collections import Counter
    counts=Counter(v);items=sorted(counts)
    def visit(prefix):
        if len(prefix)==len(v):
            yield tuple(prefix);return
        for a in items:
            if counts[a]:
                counts[a]-=1;prefix.append(a)
                yield from visit(prefix)
                prefix.pop();counts[a]+=1
    return visit([])


def weighted_key(graph,w,n):
    # Relative to one canonical topology. Permute only among vertices with the
    # same rooted colour-refinement signature, then take a weighted adjacency code.
    edges=graph['edges']; vs=sorted({v for edge in edges for v in edge})
    adj={v:set() for v in vs}
    for u,v in edges:adj[u].add(v);adj[v].add(u)
    col={v:v if v<n else n for v in vs}
    while True:
        signatures={v:(col[v],tuple(sorted(col[u] for u in adj[v]))) for v in vs}
        palette={sig:i for i,sig in enumerate(sorted(set(signatures.values())))}
        new={v:palette[s] for v,s in signatures.items()}
        if len(set(new.values()))==len(set(col.values())):
            break
        col=new
    classes=[[v for v in vs if col[v]==i] for i in sorted(set(col.values()))]
    out=None
    for perm in product(*(permutations(c) for c in classes)):
        f=dict(zip(sum(classes,[]),sum(perm,())))
        key=tuple(sorted((min(f[u],f[v]),max(f[u],f[v]),x) for (u,v),x in zip(edges,w)))
        if out is None or key<out:out=key
    return out


def solve(n,data):
    pairs=list(combinations(range(n),2))
    if n<2 or set(data)!=set(pairs) or any(not data[p] for p in pairs):
        raise ValueError('supply a nonempty multiset for every pair of at least two leaves')
    scale=lcm(*(Q(x).denominator for v in data.values() for x in v))
    scaled={p:tuple(int(Q(x)*scale) for x in data[p]) for p in pairs}
    counts={p:len(data[p]) for p in pairs}
    best=None; witnesses={}; continuum=False; topologies=0
    for code,graph in candidates(n,counts):
        topologies+=1
        A=sum((list(paths(graph,p)) for p in pairs),[])
        m=len(graph['edges']);maps=list(basis_maps(A))
        for order in product(*(distinct_orders(scaled[p]) for p in pairs)):
            vertices=cells(A,maps,sum(order,()))
            if not cover(vertices,m):
                continue
            cost=min(map(sum,vertices))
            if best is not None and cost>best:continue
            if best is None or cost<best:
                best=cost;witnesses={};continuum=False
            face=[v for v in vertices if sum(v)==cost]
            if not cover(face,m):
                continue
            if len(face)>1:
                continuum=True
            # The barycentre has positive coordinates on an attained face.
            w=tuple(sum(col)/len(face)/scale for col in zip(*face))
            key=(topologies,weighted_key(graph,w,n))
            witnesses[key]={'code':code,'edges':graph['edges'],'weights':[str(v) for v in w]}
    status=('infeasible' if best is None else 'unattained' if not witnesses else
            'infinitely many' if continuum else 'unique' if len(witnesses)==1 else 'multiple')
    return {'status':status,'infimum':str(best/scale) if best is not None else None,
            'compatible_topologies':topologies,'witnesses':list(witnesses.values())}


if __name__=='__main__':
    with open(sys.argv[1]) as f:obj=json.load(f, parse_float=Q)
    data={(i,j):row for i,j,row in obj['rows']}
    print(json.dumps(solve(obj['n'],data),indent=2))
