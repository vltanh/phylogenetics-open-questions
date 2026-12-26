"""Exact rational leaf-only covering on a weighted tree (standard library)."""
from fractions import Fraction
from itertools import combinations
from collections import Counter
import math
INF=math.inf
NINF=-math.inf

def shift(st,w):
    s,f=st
    return (s+w if s!=INF else INF, f+w if f!=NINF else NINF)

def merge(A,B,r):
    a,f=A
    b,g=B
    f=f if f!=NINF and (b==INF or f+b>r) else NINF
    g=g if g!=NINF and (a==INF or g+a>r) else NINF
    return min(a,b),max(f,g)

def cover_dp(adj,leaves,radius,costs=None):
    """(minimum cost, optimum subset count, one witness, root state count).
    adj[u][v]=adj[v][u]>=0. The tree's degree-one nodes are the leaves.
    Only listed leaves can be selected as centers.
    """
    X=set(leaves)
    if not X: return 0,1,frozenset(),1
    def price(x):return 1 if costs is None else costs[x]
    if len(adj)==1:
        x=next(iter(X))
        return price(x),1,frozenset({x}),1
    assert radius>=0 and all(price(x)>=0 for x in X)
    assert all(w>=0 and adj[v].get(u)==w
               for u in adj for v,w in adj[u].items())
    if len(X)==2 and len(adj)==2:
        a,b=sorted(X,key=repr)
        x,y=price(a),price(b)
        if adj[a][b]>radius:return x+y,1,frozenset((a,b)),1
        if x<y:return x,1,frozenset((a,)),1
        if y<x:return y,1,frozenset((b,)),1
        return x,(3 if x==0 else 2),frozenset((a,)),1
    root=next(v for v in adj if v not in X)
    def solve(v,parent):
        if v in X and parent is not None:
            return {(0,NINF):(price(v),1,frozenset({v})),
                    (INF,0):(0,1,frozenset())}
        table={(INF,NINF):(0,1,frozenset())}
        for child,w in adj[v].items():
            if child==parent:continue
            other={}
            for st,(c,n,S) in solve(child,v).items():
                key=shift(st,w)
                if key not in other or c<other[key][0]:
                    other[key]=(c,n,S)
                elif c==other[key][0]:
                    v0,n0,S0=other[key]
                    other[key]=(v0,n0+n,S0)
            tmp={}
            for sa,(ca,na,wa) in table.items():
                for sb,(cb,nb,wb) in other.items():
                    key=merge(sa,sb,radius)
                    val=ca+cb
                    if key not in tmp or val<tmp[key][0]:
                        tmp[key]=(val,na*nb,wa|wb)
                    elif val==tmp[key][0]:
                        oc,on,ow=tmp[key]
                        tmp[key]=(oc,on+na*nb,ow)
            table=tmp
        return table
    states=solve(root,None)
    good=[x for (s,f),x in states.items() if f==NINF]
    assert good
    m=min(x[0] for x in good)
    return m,sum(x[1] for x in good if x[0]==m),next(
        x[2] for x in good if x[0]==m),len(states)

def distances(adj):
    D={}
    for x in adj:
        dist={x:0}
        queue=[(x,None)]
        while queue:
            v,p=queue.pop()
            for u,w in adj[v].items():
                if u!=p:
                    dist[u]=dist[v]+w
                    queue.append((u,v))
        assert len(dist)==len(adj)
        D[x]=dist
    return D

def brute(adj,leaves,radius,costs=None,target=None):
    X=list(leaves)
    if costs is None:costs={x:1 for x in X}
    if target is None:target=len(X)
    D=distances(adj)
    good=[]
    for k in range(len(X)+1):
        for S in combinations(X,k):
            if sum(any(D[x][v]<=radius for v in S) for x in X)>=target:
                good.append(sum(costs[v] for v in S))
    best=min(good)
    return best,sum(v==best for v in good)

def cherries(adj,leaves):
    X=set(leaves)
    assert len(X)>=4
    return sum(1 for v in adj if v not in X and
               sum(u in X for u in adj[v])==2)

def cherry_budget(n,c,m):
    assert 0<=m<=n and 0<=2*c<=n
    return max((m+1)//2,m-c)

def cherry_count_optimal(n,c,m):
    assert 0<=m<=n and 0<=2*c<=n
    u=n-2*c
    if m==0:return 1
    if m>2*c:return 2**c * math.comb(u,m-2*c)
    if m%2==0:
        r=m//2
        return math.comb(c,r)*2**r
    r=m//2
    return math.comb(c,r+1)*2**(r+1)+u*math.comb(c,r)*2**r

def pda_unrooted_cherry_pmf(n,c):
    if c<2 or c>n//2:return Fraction(0)
    return Fraction(math.factorial(n)*math.factorial(n-2)*
                    math.factorial(n-4)*2**(n-2*c),
                    math.factorial(n-2*c)*math.factorial(2*n-4)*
                    math.factorial(c)*math.factorial(c-2))

def yule_rooted_cherry_pgf(N):
    F={1:[Fraction(1)],2:[Fraction(0),Fraction(1)]}
    for n in range(3,N+1):
        row=[Fraction(0)]*(n//2+1)
        for k in range(1,n):
            for i,a in enumerate(F[k]):
                for j,b in enumerate(F[n-k]):
                    row[i+j]+=a*b/Fraction(n-1)
        F[n]=row
    return F

def yule_unrooted_cherry_pgf(n,F):
    G=F[n]+[Fraction(0)]
    q=Fraction(4,(n-1)*(n-2))
    for i,p in enumerate(F[n-2]):
        G[i]-=q*p
        G[i+1]+=q*p
    return G
