"""Exact ambient distance threshold above the number of differing layers."""
from collections import deque
from functools import cache
from itertools import combinations


@cache
def successors(system):
    s=system
    out=set()
    for i,j in combinations(range(len(s)),2):
        parts=[x for k,x in enumerate(s) if k not in (i,j)]
        out.add(tuple(sorted(parts+[s[i]|s[j]])))
    for i,j,k in combinations(range(len(s)),3):
        parts=[x for l,x in enumerate(s) if l not in (i,j,k)]
        for a,b,c in ((i,j,k),(j,i,k),(i,k,j)):
            out.add(tuple(sorted(parts+[s[a]|s[b],s[b]|s[c]])))
    return frozenset(out)


def mixed_valid(a,b):
    """Criterion for attaining Hamming distance."""
    return all(a[i]==b[i] or a[i+1]==b[i+1] or
               b[i+1] in successors(a[i]) or a[i+1] in successors(b[i])
               for i in range(len(a)-1))


def tile(a,b,s):
    """Shortest local trajectory with regular boundary ranks, if it fits the allowance."""
    h=sum(x!=y for x,y in zip(a,b))
    queue=deque([(a,0)])
    parent={a:None}
    def offer(z,d,prev):
        if z not in parent:
            parent[z]=prev
            queue.append((z,d))
    while queue:
        x,d=queue.popleft()
        if x==b:
            path=[]
            while x is not None:path.append(x);x=parent[x]
            return list(reversed(path))
        if d+sum(i!=j for i,j in zip(x,b))>h+s or d>=h+s:continue
        if x[0]!=b[0] and x[1] in successors(b[0]):
            offer((b[0],)+x[1:],d+1,x)
        if x[-1]!=b[-1] and b[-1] in successors(x[-2]):
            offer(x[:-1]+(b[-1],),d+1,x)
        for i in range(1,len(x)-1):
            for y in successors(x[i-1]):
                if y!=x[i] and x[i+1] in successors(y):
                    offer(x[:i]+(y,)+x[i+1:],d+1,x)
    return None


def weave(left,right):
    """Join two local chain trajectories, synchronizing changes of the common anchor."""
    i=j=0
    route=[]
    while True:
        assert left[i][-1]==right[j][0]
        route.append(left[i]+right[j][1:])
        if i+1<len(left) and left[i+1][-1]==left[i][-1]:i+=1
        elif j+1<len(right) and right[j+1][0]==right[j][0]:j+=1
        elif i+1<len(left) and j+1<len(right):i+=1;j+=1
        else:
            assert i+1==len(left) and j+1==len(right)
            return route


def shortest_within(a,b,s):
    """Return a shortest witness if its excess is at most s, else None."""
    if s<0:return None
    if a==b:return [a]
    if s==0 and not mixed_valid(a,b):return None
    cost=[s+1]*len(a);cost[0]=0
    pred=[None]*len(a)
    for p in range(len(a)-1):
        if cost[p]>s:continue
        for q in range(p+1,min(p+s+2,len(a))):
            lo,hi=a[p:q+1],b[p:q+1]
            path=tile(lo,hi,s-cost[p])
            if path is None:continue
            extra=len(path)-1-sum(x!=y for x,y in zip(lo,hi))
            if cost[p]+extra<cost[q]:
                cost[q]=cost[p]+extra;pred[q]=(p,path)
    if cost[-1]>s:return None
    tiles=[]
    q=len(a)-1
    while q:
        q,path=pred[q]
        tiles.append(path)
    route=tiles.pop()
    for path in reversed(tiles):route=weave(route,path)
    return route


def within(a,b,s):
    return shortest_within(a,b,s) is not None


def check():
    n=4;base=tuple(1<<i for i in range(n))
    def paths(start):
        if len(start)==1:return [(start,)]
        return [(start,)+p for y in successors(start) for p in paths(y)]
    chains=paths(base)
    adj={x:[y for y in chains if sum(a!=b for a,b in zip(x,y))==1] for x in chains}
    total=0
    for start in chains:
        q=deque([start]);ds={start:0}
        while q:
            x=q.popleft()
            for y in adj[x]:
                if y not in ds:ds[y]=ds[x]+1;q.append(y)
        for end,d in ds.items():
            h=sum(a!=b for a,b in zip(start,end))
            assert mixed_valid(start,end)==(h==d)
            route=shortest_within(start,end,d-h)
            assert route[0]==start and route[-1]==end and len(route)==d+1
            assert all(y in adj[x] for x,y in zip(route,route[1:]))
            assert not within(start,end,d-h-1)
            total+=1
    print('n=4 ordered network endpoint pairs:',total)


if __name__=='__main__':check()
