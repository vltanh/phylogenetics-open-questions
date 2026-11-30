"""Exact-rational strict singleton taxon deletion for positive binary trees."""
from itertools import combinations
from fractions import Fraction as Q

def valid_input(d):
    n=len(d)
    return (all(len(r)==n for r in d)
       and all(d[i][i]==0 and all(d[i][j]==d[j][i] and d[i][j]>0
           for j in range(i)) for i in range(n)))

def strict3(d,a,b,c):
    x=sorted([d[a][b],d[a][c],d[b][c]])
    return x[0] < x[1] == x[2]

def bad(d,S):
    return next((t for t in combinations(sorted(S),3) if not strict3(d,*t)),None)

def branch(d,S,k):
    t=bad(d,S)
    if t is None:return frozenset()
    if k==0:return None
    for a in t:
        z=branch(d,S-{a},k-1)
        if z is not None:return z|{a}
    return None

def exact(d):
    assert valid_input(d)
    S=frozenset(range(len(d)))
    for k in range(len(d)+1):
        z=branch(d,S,k)
        if z is not None:return k,z
    raise AssertionError()

def approximate(d):
    assert valid_input(d)
    S=set(range(len(d)))
    while True:
        t=bad(d,S)
        if t is None:break
        S.difference_update(t)
    if len(S)==0 and len(d):S={0}
    if len(S)<2 and len(d)>=2:S={0,1}
    return frozenset(range(len(d)))-S

def height(t):
    return Q(0) if isinstance(t,int) else t[0]

def leaves(t):
    if isinstance(t,int):return frozenset([t])
    return leaves(t[1]) | leaves(t[2])

def tree(d,S=None):
    assert valid_input(d)
    if S is None:S=frozenset(range(len(d)))
    S=frozenset(S)
    if not S:raise ValueError('empty set')
    if bad(d,S) is not None:raise ValueError('forbidden triple')
    if len(S)==1:return next(iter(S))
    M=max(d[a][b] for a,b in combinations(sorted(S),2))
    a=min(S)
    L={x for x in S if x==a or d[a][x]<M}
    R=set(S)-L
    assert L and R and all(d[x][y]==M for x in L for y in R)
    left,right=tree(d,L),tree(d,R)
    assert height(left)<M/2 and height(right)<M/2
    return (M/2,left,right)

def tree_distance(t,x,y):
    if x==y:return Q(0)
    if isinstance(t,int):raise ValueError('missing taxon')
    h,L,R=t
    A,B=leaves(L),leaves(R)
    if x in A and y in A:return tree_distance(L,x,y)
    if x in B and y in B:return tree_distance(R,x,y)
    assert (x in A and y in B) or (x in B and y in A)
    return 2*h

def witness(d,S):
    t=tree(d,S)
    return leaves(t)==frozenset(S) and all(
        tree_distance(t,x,y)==d[x][y] for x,y in combinations(sorted(S),2))

def graph_reduction(n,edges):
    """The original two-taxa-per-vertex reduction in PR 460."""
    d=[[Q(0)]*(2*n) for _ in range(2*n)]
    for i,j in combinations(range(2*n),2):
        a,b=i//2,j//2
        v=4*n if a==b else 4*n+max(a,b)+1
        if a!=b and i%2==0 and j%2==0 and (a,b) in edges:v-=1
        d[i][j]=d[j][i]=Q(v)
    return d
