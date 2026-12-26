"""Exact MQI insertion search with an optional per-backbone lower bound.

Taxon 0 is the permanent outgroup. The rooted tuple on the remaining labels
represents the unrooted tree obtained by reattaching that outgroup.
"""
from collections import defaultdict
from functools import cache
from itertools import combinations, product


@cache
def labels(t):
    if isinstance(t,int):
        return frozenset([t])
    return labels(t[0]) | labels(t[1])


@cache
def locations(t):
    if isinstance(t,int):
        return ((),)
    return ((),) + tuple((side,)+p for side in range(2) for p in locations(t[side]))


@cache
def insert(t, path, x):
    if not path:
        return t,x
    a,b=t
    if path[0]==0:
        return insert(a,path[1:],x),b
    return a,insert(b,path[1:],x)


def roots():
    return [insert((1,2),p,3) for p in locations((1,2))]


def trees(n):
    frontier=roots()
    for x in range(4,n):
        frontier=[insert(t,p,x) for t in frontier for p in locations(t)]
    return frontier


@cache
def quartet(t, q):
    """Split number of sorted a,b,c,d: ab|cd, ac|bd, ad|bc."""
    a,b,c,d=q
    # An edge supporting a split meets the four labels on precisely one pair.
    def find(u):
        inside=labels(u).intersection(q)
        if len(inside)==2:
            rest=set(q)-inside
            partner=(inside if a in inside else rest)-{a}
            return (b,c,d).index(next(iter(partner)))
        if len(inside)<2 or isinstance(u,int):
            return None
        value=find(u[0])
        return value if value is not None else find(u[1])
    return find(t)


def internal(t, data):
    return sum(data[q][quartet(t,q)] for q in combinations(sorted({0}|labels(t)),4))


def columns(t, n, data):
    backbone=sorted({0}|labels(t))
    edges=locations(t)
    projected={}
    for x in sorted(set(range(n))-set(backbone)):
        private=[tuple(sorted((*u,x))) for u in combinations(backbone,3)]
        projected[x]=tuple(sum(data[q][quartet(insert(t,p,x),q)] for q in private) for p in edges)
    return projected


def certificate(t,n,data):
    return internal(t,data)+sum(min(row) for row in columns(t,n,data).values())


def minimum_and_count(t,n,data):
    """Count *full labeled unrooted trees* attaining the restricted-objective optimum."""
    rows=columns(t,n,data)
    d=len(locations(t))
    states={(0,)*d:1}
    for row in rows.values():
        best=min(row)
        next_states=defaultdict(int)
        for sizes,count in states.items():
            for i,cost in enumerate(row):
                if cost==best:
                    dst=list(sizes)
                    dst[i]+=1
                    next_states[tuple(dst)]+=count*(2*sizes[i]+1)
        states=next_states
    return internal(t,data)+sum(min(row) for row in rows.values()),sum(states.values())


def search(n,data,budget,lookahead):
    """Enumerate all feasible trees. Count each tested prefix, including rejected nodes."""
    accepted=[]
    examined=0
    def visit(t,x):
        nonlocal examined
        examined+=1
        if (certificate(t,n,data) if lookahead else internal(t,data))>budget:
            return
        if x==n:
            accepted.append(t)
            return
        for p in locations(t):
            visit(insert(t,p,x),x+1)
    for t in roots():
        visit(t,4)
    return accepted,examined


def unit(i):
    return tuple(int(i!=j) for j in range(3))


def witness(t):
    """A complete table with optimum two errors for each of t added leaves."""
    n=t+4
    anchors=range(4)
    pattern=(0,1,2,0)
    proto=None
    for base in roots():
        for p in locations(base):
            one=insert(base,p,4)
            values=tuple(quartet(one,(*u,4)) for u in combinations(anchors,3))
            if sum(a!=b for a,b in zip(values,pattern))==2:
                proto=base,p
                break
        if proto:
            break
    base,p=proto
    full=base
    # Insert above the current subtree at the same original location. All
    # single-leaf restrictions on the backbone use that edge.
    for x in range(4,n):
        full=insert(full,p,x)
    data={q:unit(quartet(full,q)) for q in combinations(range(n),4)}
    for x in range(4,n):
        for u,c in zip(combinations(anchors,3),pattern):
            data[(*u,x)]=unit(c)
    assert internal(full,data)==2*t
    return data
