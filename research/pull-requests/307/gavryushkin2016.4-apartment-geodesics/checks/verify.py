"""Independent exact checks for the common-apartment algorithm.

No floating-point optimization is used. Matrix projectors are constructed
from rational graph-incidence coordinates and exact Gaussian elimination.
"""
from itertools import combinations, permutations, product
from fractions import Fraction as Q
from random import Random
import json

from apartment import (Node, leaves, clades, pair_tables, recognize,
    validate_support, caterpillar_support, reconstruct, breakpoints,
    squared_distance, geodesic, normalize)


def topologies(xs):
    xs = tuple(xs)
    if len(xs) == 1:
        return [xs[0]]
    out = []
    for k in range(len(xs)-1):
        for rest in combinations(xs[1:], k):
            a = (xs[0],) + rest
            b = tuple(v for v in xs if v not in a)
            for ta in topologies(a):
                for tb in topologies(b):
                    out.append((ta, tb))
    return out


def dated(shape, scale=1, offset=0):
    count = [0]
    def rec(t):
        if isinstance(t, int):
            return t
        cs = tuple(rec(c) for c in t)
        count[0] += 1
        return Node(Q(scale*count[0]+offset), cs)
    return rec(shape)


def prufer_tree(code, n):
    degrees = [1]*n
    for x in code:
        degrees[x] += 1
    edges = []
    for x in code:
        v = next(v for v in range(n) if degrees[v] == 1)
        edges.append(tuple(sorted((v,x))))
        degrees[v] -= 1
        degrees[x] -= 1
    a,b = [v for v in range(n) if degrees[v] == 1]
    edges.append(tuple(sorted((a,b))))
    return sorted(edges)


def all_graph_trees(n):
    return [prufer_tree(p,n) for p in product(range(n), repeat=n-2)]


def independent_support(edges, family):
    # Traversal check, independent of the forest edge-count implementation.
    for c in family:
        seen = {next(iter(c))}
        while True:
            old = set(seen)
            for u,v in edges:
                if u in c and v in c and (u in seen or v in seen):
                    seen.update((u,v))
            if seen == old:
                break
        if seen != set(c):
            return False
    return True


def matmul(a,b):
    if not a:
        return []
    return [[sum((a[i][k]*b[k][j] for k in range(len(b))),Q(0))
             for j in range(len(b[0]))] for i in range(len(a))]


def transpose(a):
    return list(map(list,zip(*a)))


def inverse(a):
    n=len(a)
    z=[[Q(a[i][j]) for j in range(n)]+[Q(i==j) for j in range(n)]
       for i in range(n)]
    for k in range(n):
        p=next(i for i in range(k,n) if z[i][k])
        z[k],z[p]=z[p],z[k]
        x=z[k][k]
        z[k]=[v/x for v in z[k]]
        for i in range(n):
            if i!=k:
                x=z[i][k]
                z[i]=[a-x*b for a,b in zip(z[i],z[k])]
    return [r[n:] for r in z]


def feature(t,edges):
    """Construct the spectral feature without using apartment edge times."""
    t=normalize(t)
    vs=sorted(leaves(t)); n=len(vs); d=n-1
    index={v:i for i,v in enumerate(vs)}
    def diff(u,v):
        return [Q(int(index[u]==i)-int(index[v]==i)) for i in range(d)]
    basis=transpose([diff(u,v) for u,v in edges])
    binv=inverse(basis)
    events={}
    def visit(x):
        if isinstance(x,int):return
        events.setdefault(x.time,[]).append(leaves(x))
        for c in x.children:visit(c)
    visit(t)
    parts=[{v} for v in vs]
    prev=[[Q(0) for _ in range(d)] for _ in range(d)]
    f=[[Q(0) for _ in range(d)] for _ in range(d)]
    for time in sorted(events):
        for c in events[time]:
            touch=[s for s in parts if s & c]
            parts=[s for s in parts if not s & c]+[set().union(*touch)]
        cols=[]
        for c in parts:
            root=min(c)
            cols.extend([r[0] for r in matmul(binv,[[x] for x in diff(v,root)])]
                        for v in sorted(c) if v!=root)
        if cols:
            q=transpose(cols)
            proj=matmul(matmul(q,inverse(matmul(transpose(q),q))),transpose(q))
        else:
            proj=[[Q(0) for _ in range(d)] for _ in range(d)]
        f=[[f[i][j]+time*(proj[i][j]-prev[i][j]) for j in range(d)]
           for i in range(d)]
        prev=proj
    return f


def frob_sq_difference(a,b):
    return sum(((x-y)**2 for ra,rb in zip(a,b) for x,y in zip(ra,rb)),Q(0))


def main():
    rng=Random(271828)
    counts={"recognition_pairs":0,"caterpillar_supports":0,
            "spectral_chamber_pairs":0,"spectral_apartment_points":0,
            "affine_path_fixtures":0,"boundary_fixtures":0}
    for n in range(2,5):
        ts=[dated(s) for s in topologies(range(n))]
        gs=all_graph_trees(n)
        for t in ts:
            for r in ts:
                expected=any(independent_support(g,clades(t)+clades(r)) for g in gs)
                cert=recognize([t,r])
                assert cert["success"]==expected
                if expected:
                    assert independent_support(cert["edges"],clades(t)+clades(r))
                counts["recognition_pairs"]+=1
    n=5; gs=all_graph_trees(n); ts=[dated(s) for s in topologies(range(n))]
    for _ in range(150):
        t,r=rng.choices(ts,k=2)
        assert recognize([t,r])["success"] == any(
            independent_support(g,clades(t)+clades(r)) for g in gs)
        counts["recognition_pairs"]+=1
    for n in range(2,6):
        for shape in topologies(range(n)):
            t=dated(shape)
            for order in permutations(range(n)):
                g=caterpillar_support(t,order)
                family=clades(t)+[frozenset(order[:k]) for k in range(2,n+1)]
                assert independent_support(g,family)
                counts["caterpillar_supports"]+=1
    for n in range(2,5):
        for g in all_graph_trees(n):
            for shape in topologies(range(n)):
                t,r=dated(shape),dated(shape,scale=2,offset=3)
                f,h=feature(t,g),feature(r,g)
                expected=sum(Q(k+3)**2 for k in range(1,n))
                assert frob_sq_difference(f,h)==expected
                counts["spectral_chamber_pairs"]+=1
            for _ in range(5):
                x=[Q(rng.randrange(8),rng.randrange(1,4)) for _ in g]
                t=reconstruct(list(range(n)),g,x)
                f=feature(t,g)
                assert f==[[x[i] if i==j else Q(0) for j in range(n-1)]
                           for i in range(n-1)]
                counts["spectral_apartment_points"]+=1
    for n in range(2,9):
        for _ in range(20):
            g=prufer_tree([rng.randrange(n) for _ in range(n-2)],n)
            a=[Q(rng.randrange(8),rng.randrange(1,4)) for _ in g]
            b=[Q(rng.randrange(8),rng.randrange(1,4)) for _ in g]
            t,r=reconstruct(list(range(n)),g,a),reconstruct(list(range(n)),g,b)
            cert=recognize([t,r]); assert cert["success"]
            assert squared_distance(*cert["times"])==squared_distance(a,b)
            points=breakpoints(a,b)
            assert len(points)<=2+(n-1)*(n-2)//2
            for s in points:
                h=[(1-s)*x+s*y for x,y in zip(a,b)]
                u=reconstruct(list(range(n)),g,h)
                heights,_=pair_tables(u)
                assert [heights[e] for e in g]==h
            counts["affine_path_fixtures"]+=1
    # The recognized class is proper: the four forced pairs form a cycle.
    t=Node(Q(3),(Node(Q(1),(0,1)),Node(Q(2),(2,3))))
    r=Node(Q(3),(Node(Q(1),(0,2)),Node(Q(2),(1,3))))
    cert=recognize([t,r]); assert (cert["score"],cert["bound"])==(9,10)
    # Equal-time parent refinements must not affect recognition or coordinates.
    zero=Node(Q(0),(Node(Q(0),(0,1)),Node(Q(0),(2,3))))
    star=Node(Q(0),(0,1,2,3))
    assert recognize([zero,r])==recognize([star,r])
    assert recognize([zero,star])["success"]
    counts["boundary_fixtures"]+=3
    # Paper example.
    t=Node(Q(5),(Node(Q(3),(Node(Q(1),(0,1)),2)),3))
    r=Node(Q(8),(Node(Q(2),(0,3)),Node(Q(4),(1,2))))
    result=geodesic(t,r)
    assert result["squared_distance"]=="59"
    assert result["breakpoints"]==["0","1/3","2/5","1/2","1"]
    print(json.dumps({"status":"PASS","checks":counts,
                      "paper_example":result},indent=2))


if __name__=="__main__":
    main()
