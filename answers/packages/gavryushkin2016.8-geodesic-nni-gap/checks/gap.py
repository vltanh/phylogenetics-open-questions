"""NNI itineraries of Euclidean time-tree geodesics."""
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
    """Exact compact itinerary with optional tree output.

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



def _merge(parts, left, right):
    return (parts - {left, right}) | {left | right}


def _block(parts, i):
    return next(block for block in parts if i in block)


def _chain(events):
    """Each pair of representatives specifies a merger of their current blocks."""
    events = list(events)
    n = len(events) + 1
    if n < 2:
        raise ValueError('A ranked tree needs a merger')
    parts = frozenset(frozenset([i]) for i in range(n))
    chain, times, edges = [parts], [], []
    for i, j, t in events:
        t = Q(t)
        if t <= 0 or (times and t <= times[-1]):
            raise ValueError('Use strictly increasing positive times')
        if i not in range(n) or j not in range(n):
            raise ValueError('Unknown taxon')
        a, b = _block(parts, i), _block(parts, j)
        if a == b:
            raise ValueError('A merger needs distinct blocks')
        parts = _merge(parts, a, b)
        chain.append(parts)
        times.append(t)
        edges.append((i, j))
    return chain, times, edges


def _match(lower, upper, end_edges):
    """First endpoint prefix joining the merged blocks modulo lower."""
    a, b = lower - upper
    rep = {i: min(c) for c in lower for i in c}
    u, v = min(a), min(b)
    for rank, (x, y) in enumerate(end_edges):
        l, r = rep[x], rep[y]
        if l != r:
            rep = {i: l if k == r else k for i, k in rep.items()}
            if rep[u] == rep[v]:
                return rank
    raise ValueError('The final flag does not span the taxa')


def _tree(chain):
    tree = {c: min(c) for c in chain[0]}
    for before, after in zip(chain, chain[1:]):
        a, b = before - after
        tree[a | b] = fork(tree[a], tree[b])
    return tree[next(iter(chain[-1]))]


def _prefix_meet(low, high, edges, cut):
    """Recover taxon pairs in high intersected with the join of low and an end prefix."""
    rep = {v: min(c) for c in low for v in c}
    for x, y in edges[:cut]:
        left, right = rep[x], rep[y]
        if left != right:
            rep = {i: left if k == right else k for i,k in rep.items()}
    classes = {}
    for c in high:
        tag = min(c)
        for v in c:
            classes.setdefault((tag, rep[v]), set()).add(v)
    return frozenset(map(frozenset, classes.values()))


def nni_itinerary(first, second, compare=False):
    """Test for an NNI itinerary with isolated changes of unranked topology.

    Supply increasing (leaf, leaf, time) mergers. The labels are 0 through
    the number of events. Ranks and matching values in the output start at
    zero. A negative result concerns a path without inserting extra binary
    trees at a single instant. Optional ordinary NNI search is exponential.
    """
    chain, a, _ = _chain(first)
    target, end, edges = _chain(second)
    if len(a) != len(end):
        raise ValueError('Taxon counts differ')
    m = len(a)
    match = [_match(chain[i], chain[i+1], edges) for i in range(m)]
    assert sorted(match) == list(range(m))
    b = [end[j] for j in match]
    hits = {}
    for i,j in combinations(range(m), 2):
        if b[i] > b[j]:
            t = (a[j]-a[i])/(a[j]-a[i]+b[i]-b[j])
            hits[t] = hits.get(t,0)+1
    bound = sum((x-y)**2 for x,y in zip(a,b))
    result = {'matching': match, 'squared_lower_bound': str(bound),
              'simple': all(k == 1 for k in hits.values())}
    start, finish = _tree(chain), _tree(target)
    original = clades(start)
    shared = original & clades(finish)
    r = len(original - shared)
    labels, previous = list(range(m)), original
    events = []
    for t, total in sorted(hits.items()):
        heights = [(1-t)*x+t*y for x,y in zip(a,b)]
        i = 0
        swaps = 0
        while i < m:
            j = i+1
            while j < m and heights[labels[i]] == heights[labels[j]]:
                j += 1
            if j > i+1:
                swaps += (j-i)*(j-i-1)//2
                labels[i:j] = reversed(labels[i:j])
                for rank in range(i+1,j):
                    threshold = match[labels[rank-1]]+1
                    parts = _prefix_meet(chain[i], chain[j], edges, threshold)
                    if len(parts) != m+1-rank:
                        return dict(result, chord=False, nni=False,
                                    reason='nonpartition prefix', time=str(t),
                                    prefix_length=rank, blocks=sorted(map(sorted,parts)))
                    chain[rank] = parts
            i = j
        assert swaps == total
        current = frozenset(next(iter(upper-lower))
                            for lower,upper in zip(chain,chain[1:]))
        assert shared <= current
        d = len(previous-current)
        events.append({'time': str(t), 'crossings': total,
                       'kind': 'jump' if d > 1 else 'NNI' if d else 'rank',
                       'removed': sorted(map(sorted,previous-current)),
                       'added': sorted(map(sorted,current-previous))})
        previous = current
    assert chain == target and previous == clades(finish)
    result.update(chord=True, squared_distance=str(bound), events=events,
                  clade_difference=r)
    if any(e['kind']=='jump' for e in events):
        return dict(result, nni=False, reason='simultaneous clade changes')
    count = sum(e['kind']=='NNI' for e in events)
    assert r <= count <= r*(r+1)//2
    result.update(nni=True, topology_changes=count)
    if compare:
        distance = nni_distance(start,finish)
        assert r <= distance <= count
        result.update(nni_distance=distance, shortest=(distance == count))
    return result


def triplet_lower_bound(a, b):
    """An ordinary rooted NNI lower bound from conflicting rooted triples."""
    if leaves(a) != leaves(b):
        raise ValueError('Taxa differ')
    first, second = clades(a), clades(b)
    best = len(first - second)
    def depth(family, x, y, z):
        return sum(x in c and y in c and z not in c for c in family)
    for x in leaves(a):
        for y,z in combinations(leaves(a)-{x}, 2):
            for f,g in [(first, second), (second, first)]:
                p, q = depth(f,x,y,z), depth(g,x,z,y)
                if p and q:
                    best = max(best,p+q-1)
    return best



if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('n',type=int);p.add_argument('--trees',action='store_true')
    args=p.parse_args();a,b=rational_fixture(args.n)
    out=itinerary(a,b,args.trees)
    out['start_times']=list(map(str,a));out['end_times']=list(map(str,b))
    out['nni_distance']=2*args.n-5
    out['shortcut_moves']=2*args.n-5
    if args.trees:out['shortcut']=shortcut(args.n)
    print(json.dumps(out,indent=2))
