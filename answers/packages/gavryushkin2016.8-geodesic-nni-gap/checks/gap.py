"""Exact caterpillar t-geodesic itinerary and ordinary rooted-NNI shortcut."""
from fractions import Fraction as Q
from itertools import combinations
from collections import deque
import argparse,json


def fork(a,b):
    return tuple(sorted((a,b),key=repr))


def comb(seed,seq):
    for x in seq:seed=fork(seed,x)
    return seed


def leaves(t):
    return frozenset([t]) if isinstance(t,int) else leaves(t[0])|leaves(t[1])


def clades(t):
    if isinstance(t,int):return frozenset()
    return frozenset([leaves(t)])|clades(t[0])|clades(t[1])


def neighbors(t):
    if isinstance(t,int):return set()
    a,b=t; out=set()
    for x,y in [(a,b),(b,a)]:
        if not isinstance(x,int):
            p,q=x
            out.add(fork(fork(y,p),q))
            out.add(fork(fork(y,q),p))
        for z in neighbors(x):out.add(fork(z,y))
    return out


def shortcut(n):
    """A literal valid 2n-5-move path between opposite combs, n>=3."""
    if n<3:raise ValueError('At least three taxa are required')
    m=n-1
    path=[]
    for k in range(1,m):
        A=comb(1,range(2,k+1))
        path.append(comb(fork(A,0),range(k+1,m+1)))
    B=fork(0,m)
    for k in range(m-1,0,-1):
        A=comb(1,range(2,k+1))
        path.append(fork(A,B))
        B=fork(k,B)
    assert len(path)-1==2*n-5
    return path


def rational_fixture(n):
    if n<3:raise ValueError('At least three taxa are required')
    m=n-1
    a=[Q(2**i) for i in range(1,m+1)]
    M=Q(4**(m+1))
    b=[M-x*x for x in a]
    return a,b


def inversion_pairs(labels,values):
    """Enumerate inversions in O(m log m + K) operations by merge sort."""
    pairs=[]
    def visit(xs):
        if len(xs)<2:return xs
        q=len(xs)//2
        a=visit(xs[:q]);b=visit(xs[q:]);out=[];i=j=0
        while i<len(a) and j<len(b):
            if values[a[i]]<values[b[j]]:out.append(a[i]);i+=1
            else:
                pairs.extend((x,b[j]) for x in a[i:])
                out.append(b[j]);j+=1
        return out+a[i:]+b[j:]
    visit(list(labels))
    return pairs


def itinerary(a,b,include_trees=False):
    """Exact compact itinerary; full tree output is explicitly optional.

    Event enumeration/sorting costs O(m log m + K log(K+1)) arithmetic
    operations, where K is the inversion count. Full trees add their output
    and reconstruction cost. Simultaneous events remain grouped, without
    claiming a binary NNI path at a multifurcation.
    """
    a,b=list(map(Q,a)),list(map(Q,b))
    if len(a)!=len(b) or not a:raise ValueError('Equal positive dimensions required')
    if min(a+b)<0:raise ValueError('Times must be nonnegative')
    if len(set(a))!=len(a) or len(set(b))!=len(b):
        raise ValueError('Endpoint event times must be distinct')
    initial=sorted(range(1,len(a)+1),key=lambda i:a[i-1])
    final=sorted(initial,key=lambda i:b[i-1])
    pairs=inversion_pairs(initial,{i:b[i-1] for i in initial})
    events={}
    for i,j in pairs:
        x,y=a[i-1]-a[j-1],b[i-1]-b[j-1]
        s=x/(x-y)
        events.setdefault(s,[]).append((i,j))
    groups=sorted(events.items())
    result={'taxa':len(a)+1,'squared_distance':str(sum((x-y)**2 for x,y in zip(a,b))),
      'events':[{'s':str(s),'crossing_pairs':ps} for s,ps in groups],
      'inversions':len(pairs),'simple':all(len(ps)==1 for _,ps in groups),
      'initial_order':initial,'final_order':final}
    if include_trees:
        times=[Q(0)]+[s for s,_ in groups]+[Q(1)]
        orders=[]
        for left,right in zip(times,times[1:]):
            t=(left+right)/2
            orders.append(sorted(initial,key=lambda i:(1-t)*a[i-1]+t*b[i-1]))
        result['orders']=orders
        result['trees']=[comb(0,o) for o in orders]
    return result


def nni_distance(a,b):
    if a==b:return 0
    seen={a};q=deque([(a,0)])
    while q:
        t,k=q.popleft()
        for u in neighbors(t):
            if u==b:return k+1
            if u not in seen:seen.add(u);q.append((u,k+1))
    raise AssertionError('Disconnected NNI graph')


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('n',type=int);p.add_argument('--trees',action='store_true')
    args=p.parse_args();a,b=rational_fixture(args.n)
    out=itinerary(a,b,args.trees)
    out['start_times']=list(map(str,a));out['end_times']=list(map(str,b))
    out['shortcut_moves']=2*args.n-5
    if args.trees:out['shortcut']=shortcut(args.n)
    print(json.dumps(out,indent=2))
