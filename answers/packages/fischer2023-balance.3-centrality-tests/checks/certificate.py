"""Only integer and rational arithmetic is used for the theorem certificates."""
from functools import cache
from fractions import Fraction as Q
from math import isqrt

LEAF=()
def comb(n):
    return LEAF if n==1 else (LEAF,comb(n-1))
def perfect(h):
    return LEAF if h==0 else (perfect(h-1),perfect(h-1))
def D(k):
    return perfect(2) if k==0 else (LEAF,D(k-1))
E=(comb(2),comb(3))
F=(LEAF,(comb(2),(comb(2),comb(3))))


def unordered_shape(tree):
    return tuple(sorted(unordered_shape(child) for child in tree))


def graph(t):
    children=[]
    parent=[]
    def visit(x,p):
        v=len(children)
        children.append([])
        parent.append(p)
        for c in x:children[v].append(visit(c,v))
        return v
    visit(t,-1)
    return children,[a+([p] if p>=0 else []) for a,p in zip(children,parent)]


def closeness(g):
    result=[]
    for root in range(len(g)):
        order=[root];dist={root:0}
        for v in order:
            for u in g[v]:
                if u not in dist:
                    order.append(u);dist[u]=dist[v]+1
        x=Q(1,sum(dist.values()))
        result.append((x,x))
    return result


def square_root(q):
    scale=10**18
    lo=isqrt((q.numerator*scale**2)//q.denominator)
    return Q(lo,scale),Q(lo+1,scale)


def perron(t):
    children,g=graph(t);N=len(g)
    z=[1]*N
    for _ in range(100):z=[v+sum(z[j] for j in g[i]) for i,v in enumerate(z)]
    ray=[Q(sum(z[j] for j in g[i]),z[i]) for i in range(N)]
    def coordinates(lam):
        ratios=[Q(0)]*N
        for v in reversed(range(1,N)):
            denominator=lam-sum(ratios[u] for u in children[v])
            assert denominator>0
            ratios[v]=1/denominator
        xs=[Q(1)]*N
        for v in range(N):
            for u in children[v]:xs[u]=xs[v]*ratios[u]
        return xs
    lo,hi=coordinates(max(ray)),coordinates(min(ray))
    lnorm=square_root(sum(x*x for x in lo))[0]
    hnorm=square_root(sum(x*x for x in hi))[1]
    return [(x/hnorm,y/lnorm) for x,y in zip(lo,hi)],[(x/min(hi),y/min(lo)) for x,y in zip(lo,hi)]


@cache
def summaries(t):
    datasets=[closeness(graph(t)[1]),*perron(t)]
    ans=[]
    for idx,masses in enumerate(datasets):
        N=len(masses)
        lo=sorted(x for x,y in masses);hi=sorted(y for x,y in masses)
        a,b=sum(lo)/N,sum(hi)/N
        if idx==1: var=(Q(1,N)-b*b,Q(1,N)-a*a)
        else: var=(sum(x*x for x in lo)/N-b*b,sum(y*y for y in hi)/N-a*a)
        ans.append([(lo[-1],hi[-1]),(lo[0],hi[0]),(a,b),(lo[N//2],hi[N//2]),var])
    return ans


# Each pair (T,U) witnesses the failure of strict balance at a caterpillar unless flagged P,
# in which case uniqueness fails at a perfect maximum. Imbalance is tested at a caterpillar.
# Directions compare the alternate shape with the distinguished shape.
B=[(4,D(0)),(8,F),(4,D(0)),(4,D(0)),(4,D(0))]
I=[(5,D(1)),(4,D(0)),(5,D(1)),(6,D(2)),(5,D(1))]
BE=[(4,D(0)),(7,D(3)),(5,D(1)),(4,D(0)),(4,D(0))]
IE=[(5,D(1)),(4,D(0)),(4,D(0)),(5,E),(5,D(1))]
BA=[(4,D(0))]*5
IA=[(6,D(2)),(4,D(0)),(7,D(3)),(9,D(5)),(6,D(2))]


def certify():
    micros=[[(-11112,5494),(0,3676),(-3745,1225),(-8929,0),(-73,16)],
            [(-76451,19481),(-2619,70661),(-504,5738),(-30801,1686),(-4066,306)]]
    for m,(mins,maxs) in enumerate([(B,I),(BE,IE),(BA,IA)]):
        for j in range(5):
            for wrong,table in [('balance',mins),('imbalance',maxs)]:
                n,t=table[j]
                ref=perfect(3) if m==0 and j==1 and wrong=='balance' else comb(n)
                x=summaries(ref)[m][j];y=summaries(t)[m][j]
                assert unordered_shape(ref) != unordered_shape(t)
                if m == 2 and j == 1:
                    # Normalization makes the actual minimum one. Check it is enclosed on both inputs.
                    assert x[0] <= 1 <= x[1] and y[0] <= 1 <= y[1]
                    continue
                if m<2:
                    target=micros[m][j][wrong=="imbalance"]
                    assert ((y[0]-x[1])*10**6)//1==target==((y[1]-x[0])*10**6)//1
                if m==0 and j==1 and wrong=='balance':
                    assert x==y==(Q(1,57),Q(1,57))
                elif m==0 and j==3 and wrong=='imbalance':
                    assert x==y==(Q(1,30),Q(1,30))
                elif wrong=='balance':
                    assert y[1]<x[0],(m,j,wrong)
                else:
                    assert y[0]>x[1],(m,j,wrong)
    print('Balance and imbalance witnesses, exact ties and reported floors verified with rational arithmetic.')


if __name__=='__main__':certify()
