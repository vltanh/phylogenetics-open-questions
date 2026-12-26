"""A polynomial st-orientation, exhaustive tests and the tree-of-galls packing obstruction."""
from itertools import combinations, product
from fractions import Fraction
from collections import deque


def component(g,start,allowed):
    vertices={start};stack=[start]
    for v in stack:
        for w in g[v]&allowed:
            if w not in vertices:vertices.add(w);stack.append(w)
    return vertices


def three_connected(g):
    if min(map(len,g))<3:return False
    vs=set(range(len(g)))
    for pair in combinations(vs,2):
        allowed=vs-set(pair)
        if component(g,next(iter(allowed)),allowed)!=allowed:return False
    return True


def st_order(g,omitted,s,t):
    order=[s,t]
    pending=set(range(len(g)))-{s,t,omitted}
    while pending:
        block=component(g,next(iter(pending)),pending)
        contacts={v:u for u in block for v in g[u]&set(order)}
        v,w=list(contacts)[:2]
        if order.index(v)>order.index(w):v,w=w,v
        start,goal=contacts[v],contacts[w]
        via={start:None};stack=[start]
        for x in stack:
            if x==goal:break
            for y in g[x]&block:
                if y not in via:via[y]=x;stack.append(y)
        ear=[];x=goal
        while x is not None:ear.append(x);x=via[x]
        ear.reverse()
        where=order.index(v)+1
        order[where:where]=ear;pending-=set(ear)
    return order


def orient(g):
    u,t=next((u,v) for u,v in combinations(range(len(g)),2) if v not in g[u])
    s=next(iter(g[t]))
    return st_order(g,u,s,t)+[u],{u,t}


def orientation_check():
    count=0
    for n in range(5,7):
        vs=range(n);es=list(combinations(vs,2))
        for mask in range(1<<len(es)):
            if mask.bit_count()<((3*n+1)//2) or mask.bit_count()==len(es):continue
            g=[set() for _ in vs]
            for j,(a,b) in enumerate(es):
                if mask>>j&1:g[a].add(b);g[b].add(a)
            if not three_connected(g):continue
            order,sinks=orient(g);position={a:i for i,a in enumerate(order)}
            assert len(position)==n
            indeg=[sum(position[b]<position[a] for b in g[a]) for a in vs]
            outdeg=[len(g[a])-indeg[a] for a in vs]
            assert indeg.count(0)==1 and {a for a in vs if outdeg[a]==0}==sinks
            assert all((i,j)!=(1,1) for i,j in zip(indeg,outdeg))
            count+=1
    print(count,'labelled noncomplete three-connected graphs on 5 and 6 vertices')


def gall_tree(h):
    arcs=[];vertices=[]
    def new():
        i=len(vertices);vertices.append(i);return i
    def grow(level):
        s=new()
        if level:
            v=new();r=new();arcs.extend([(s,v),(s,r),(v,r)])
            arcs.append((v,grow(level-1)));arcs.append((r,grow(level-1)))
        return s
    grow(h);return len(vertices),arcs


def check_galls(h):
    N,arcs=gall_tree(h);incoming=[0]*N;outgoing=[0]*N;g=[[] for _ in range(N)]
    for a,b in arcs:
        assert a<b
        incoming[b]+=1;outgoing[a]+=1;g[a].append(b);g[b].append(a)
    assert (incoming[0],outgoing[0])==(0,2)
    assert all((a,b) in [(1,0),(1,2),(2,1)] for a,b in zip(incoming[1:],outgoing[1:]))
    assert all(not outgoing[a] or any(a<b and incoming[b]==1 for b in g[a]) for a in range(N))
    ds={0:0};q=deque([0])
    while q:
        a=q.popleft()
        for b in g[a]:
            if b not in ds:ds[b]=ds[a]+1;q.append(b)
    r=2**h-1
    assert incoming.count(2)==r and N-len(arcs)==1-r and max(ds.values())==2*h
    return r


if __name__=='__main__':
    orientation_check()
    for h in range(1,14):r=check_galls(h)
    # sqrt(3)/4 > 2/5, pi < 22/7; each gall bounds a disjoint unit equilateral area.
    assert r*Fraction(2,5)>Fraction(22,7)*(2*13)**2
    print('Binary tree-child cactus constructions at heights 1 to 13; packing obstruction at 8,191 triangle galls.')
