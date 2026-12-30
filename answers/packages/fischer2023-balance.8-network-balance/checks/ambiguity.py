"""Forward DAG flow, direct route enumeration and independent gall-extremum checks."""
from fractions import Fraction as Q
from itertools import combinations
from math import log2, isclose
from functools import lru_cache
from collections import Counter, defaultdict
from heapq import heapify, heappush, heappop


def entropy(ps):
    return sum(-float(p)*log2(float(p)) for p in ps if p)


def flow(adj):
    """Root 0, with strictly increasing vertex numbers along every arc."""
    incoming=[[] for _ in adj]
    reach=[Q(0)]*len(adj)
    reach[0]=Q(1)
    for v,children in enumerate(adj):
        for u in children:
            edge=reach[v]/len(children)
            incoming[u].append(edge)
            reach[u]+=edge
    probs=[reach[i] for i,a in enumerate(adj) if not a]
    reverse=sum(float(p)*entropy([x/p for x in parents]) for p,parents in zip(reach,incoming) if parents)
    forward=sum(float(p)*log2(len(a)) for p,a in zip(reach,adj) if a)
    cap = sum(float(q)*log2(len(row)) for q,row in zip(reach,incoming) if row)
    equality = all(len(set(row)) <= 1 for row in incoming)
    assert all(x > 0 for x in reach)
    assert sum(probs) == 1
    assert reverse <= cap + 1e-11
    assert isclose(reverse, cap, rel_tol=0, abs_tol=1e-11) == equality
    return entropy(probs),reverse,forward


def paths(adj):
    routes=defaultdict(list)
    def visit(v,q):
        if not adj[v]:
            routes[v].append(q)
        for child in adj[v]:
            visit(child,q/len(adj[v]))
    visit(0,Q(1))
    endpoint=entropy([sum(ps) for ps in routes.values()])
    reverse=sum(float(sum(ps))*entropy([p/sum(ps) for p in ps]) for ps in routes.values())
    path=entropy([p for ps in routes.values() for p in ps])
    return endpoint,reverse,path


def all_dags(n):
    edges=list(combinations(range(n),2))
    for mask in range(1<<len(edges)):
        adj=[[] for _ in range(n)]
        childset=set()
        for i,(u,v) in enumerate(edges):
            if mask>>i & 1:
                adj[u].append(v)
                childset.add(v)
        if len(childset)==n-1: yield adj


def gall(a,b):
    p,q=Q(1,2**(a+1)),Q(1,2**(b+1))
    exits=[p+q]+[Q(1,2**(k+2)) for n in [a,b] for k in range(n)]
    gain=float(p+q)*entropy([p/(p+q),q/(p+q)])
    return exits,gain


def greedy(r,normal):
    spectrum,gain=gall(int(normal),1)
    masses=[Q(-1)]
    walk=Q(0)
    for _ in range(r):
        p=-heappop(masses)
        walk+=p
        for x in spectrum:heappush(masses,-p*x)
    return gain*float(walk)


@lru_cache(None)
def allocations(total,k):
    if k==1: return [(total,)]
    return [(i,*a) for i in range(total+1) for a in allocations(total-i,k-1)]


def brute(n,r,normal):
    """Optimize over every ordinary binary split, every pair of arm lengths and resource allocation."""
    @lru_cache(None)
    def dp(n,r):
        if r==0:return 0.0
        if n < 1+(1+int(normal))*r: return float('-inf')
        best=float('-inf')

        def objective(probs,subr):
            m=len(probs)
            if m>n:return float('-inf')
            return max(sum(float(p)*dp(a+1,b) for p,a,b in zip(probs,leaves,counts))
                       for leaves in allocations(n-m,m) for counts in allocations(subr,m))
        best=max(best,objective([Q(1,2),Q(1,2)],r))
        for a in range(int(normal),n-1):
            for b in range(max(a,1),n-a):
                ps,g=gall(a,b)
                best=max(best,g+objective(ps,r-1))
        return best
    return dp(n,r)


def check():
    total=0
    for n in range(1,7):
        for adj in all_dags(n):
            e,r,h=flow(adj)
            direct=paths(adj)
            assert all(isclose(a,b,abs_tol=1e-11) for a,b in zip((e,r,h),direct))
            assert isclose(e+r,h,abs_tol=1e-11)
            retic=any(c>1 for c in Counter(w for cs in adj for w in cs).values())
            assert (r>0)==retic
            total+=1
    print(total,"rooted topologically ordered DAGs of one through six vertices")
    cases=0
    for normal in [False,True]:
        for n in range(1,9):
            for r in range((n-1)//(1+int(normal))+1):
                actual=brute(n,r,normal)
                assert isclose(actual,greedy(r,normal),abs_tol=1e-11),(n,r,normal,actual)
                cases+=1
        probs,gain=gall(int(normal),1)
        for r in range(101):
            u=greedy(r,normal);ln=log2(1+(len(probs)-1)*r)
            assert gain/entropy(probs)*(ln+log2(float(min(probs))))-1e-9 <= u <= gain/entropy(probs)*ln+1e-9
    print(cases,"fixed-leaf and fixed-reticulation maxima, and both entropy bounds through 100 galls")


if __name__=='__main__':check()
