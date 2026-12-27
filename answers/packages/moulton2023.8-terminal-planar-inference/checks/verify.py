from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random
from planar import best_order, full_tree_order, interval_network, tree_route

def trees(i,j):
    if i==j:
        yield i
    else:
        for k in range(i,j):
            for left in trees(i,k):
                for right in trees(k+1,j):
                    yield left,right

def clades(t):
    if not isinstance(t,tuple):
        return [frozenset([t])]
    left,right = clades(t[0]),clades(t[1])
    return left+right+[left[-1]|right[-1]]

def realized(arcs, leaves, root):
    children = defaultdict(list)
    used = set(arcs)
    for u,v in arcs:
        children[u].append(v)
    label = {v:x for x,v in leaves.items()}
    visited = set()
    def go(v):
        assert v not in visited
        visited.add(v)
        if not children[v]:
            return label[v]
        kids = [go(u) for u in children[v]]
        assert len(kids) in (1,2)
        return kids[0] if len(kids)==1 else tuple(kids)
    t = go(root)
    assert all(x in visited and y in visited for x,y in used)
    return t

def intersects(a,b,c,d):
    def orient(p,q,r):
        return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
    def on(p,q,r):
        return all(min(x,y)<=z<=max(x,y) for x,y,z in zip(p,q,r))
    u,v,w,z = orient(a,b,c),orient(a,b,d),orient(c,d,a),orient(c,d,b)
    return ((u*v<0 and w*z<0) or (u==0 and on(a,b,c)) or (v==0 and on(a,b,d))
            or (w==0 and on(c,d,a)) or (z==0 and on(c,d,b)))

def respects(order,rows):
    pos = {x:i for i,x in enumerate(order)}
    return all(max(pos[x] for x in r)-min(pos[x] for x in r)+1 == len(r) for r in rows)

def run():
    rng = Random(677)
    route_count = profile_count = matrix_count = 0
    for n in range(1,13):
        seq = list(range(n))
        coords,arcs,leaves = interval_network(seq)
        assert len(set(coords.values())) == len(coords)
        assert all(coords[a][1] > coords[b][1] for a,b in arcs)
        for a,b in arcs:
            for c,d in arcs:
                if {a,b}.isdisjoint({c,d}):
                    assert not intersects(coords[a],coords[b],coords[c],coords[d])
        if n <= 9:
            for t in trees(0,n-1):
                edges = tree_route(t,seq)
                actual = realized(edges,leaves,(0,n-1,0))
                assert set(clades(t)) == set(clades(actual))
                route_count += 1
    for n in range(3,8):
        seq = list(range(n))
        possible = [(a,b,c) for a,b in combinations(seq,2) for c in seq if c not in (a,b)]
        orders = list(permutations(seq))
        if n<=4:
            samples = [[(*t,1) for i,t in enumerate(possible) if mask>>i&1]
                       for mask in range(1<<len(possible))]
        else:
            samples = [[(*t,Fraction(rng.randrange(7),3)) for t in possible if rng.random()<.2]
                       for _ in range(8)]
        for obs in samples:
            score,order = best_order(n,obs)
            def total(o):
                rank = {x:i for i,x in enumerate(o)}
                return sum(w for a,b,c,w in obs if (rank[a]<rank[c]) == (rank[b]<rank[c]))
            assert score == total(order) == max(map(total,orders))
            profile_count += 1
    for n in range(2,8):
        seq = list(range(n))
        rows = [frozenset(g) for k in range(2,n) for g in combinations(seq,k)]
        samples = ([{r for i,r in enumerate(rows) if bits>>i&1} for bits in range(1<<len(rows))]
                   if n<=4 else [set(rng.sample(rows,rng.randrange(min(14,len(rows))+1))) for _ in range(100)])
        orders = list(permutations(seq))
        for family in samples:
            order = full_tree_order(n,family)
            assert (order is not None) == any(respects(o,family) for o in orders)
            assert order is None or respects(order,family)
            matrix_count += 1
    print(f"{route_count} ordered-tree subdivisions, {profile_count} weighted profiles, {matrix_count} clade matrices; straight-line drawings through 12 labels")

if __name__=="__main__":
    run()
