"""Exact counts, explicit unordered grafting, and weighted skeleton checks."""
from functools import cache
from itertools import product


def join(a, b):
    return tuple(sorted((a,b)))


@cache
def shapes(n):
    if n == 1:
        return frozenset({()})
    return frozenset(join(a,b) for i in range(1,n//2+1) for a in shapes(i) for b in shapes(n-i))


def paths(t,p=()):
    if not t:
        yield p
    else:
        for i, child in enumerate(t):
            yield from paths(child,p+(i,))


def replace(t,p,new):
    if not p:
        return new
    i=p[0]
    return join(t[1-i],replace(t[i],p[1:],new))


def encoded_pair(a,b):
    p=max(paths(a),key=lambda x:(len(x),x))
    return replace(a,p,b)


def count_series(limit):
    w=[0,1]
    for n in range(2,limit+1):
        total=sum(w[i]*w[n-i] for i in range(1,(n+1)//2))
        if n%2==0:
            half=w[n//2]
            total+=half*(half+1)//2
        w.append(total)
    return w


def compositions(n,k):
    if k==1:
        yield (n,)
    else:
        for j in range(1,n-k+2):
            for c in compositions(n-j,k-1):
                yield (j,)+c


def plug(tree,subs):
    if not tree:
        return next(subs)
    return join(plug(tree[0],subs),plug(tree[1],subs))


if __name__=='__main__':
    w=count_series(200)
    for a in range(1,201):
        for b in range(1,202-a):
            eq=min(a,b)==1 or (a,b)==(2,2)
            assert w[a]*w[b] <= w[a+b-1]
            assert (w[a]*w[b]==w[a+b-1])==eq
    for n in range(2,201):
        for a in range(1,n//2+1):
            b=n-a
            count=w[a]*w[b] if a!=b else w[a]*(w[a]+1)//2
            assert count<=w[n-1]
            assert (count==w[n-1])==(a==1 or (a,b)==(2,2))
    for a in range(1,10):
        for b in range(1,10):
            images={encoded_pair(x,y) for x in shapes(a) for y in shapes(b)}
            assert len(images)==w[a]*w[b]
    seen=0
    for n in range(1,12):
        for k in range(1,min(6,n)+1):
            for sizes in compositions(n,k):
                heavy=[w for w in sizes if w>1]
                eq=len(heavy)<=1 or heavy==[2,2]
                for t in shapes(k):
                    completed={plug(t,iter(ts)) for ts in product(*(shapes(i) for i in sizes))}
                    assert len(completed)<=w[n-k+1]
                    assert (len(completed)==w[n-k+1])==eq, (t,sizes)
                    seen+=1
    print("Product equality checked through a+b−1=200; cherry optima through n=200.")
    print("Explicit graft injections checked for a,b=1..9.")
    print("Verified",seen,"ordered weight assignments on canonical binary skeletons, n≤11, k≤6.")
