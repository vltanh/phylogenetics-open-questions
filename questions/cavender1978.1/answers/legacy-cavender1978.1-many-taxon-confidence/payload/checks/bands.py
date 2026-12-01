"""Rational pair bands, candidate path rows and exact Farkas certificates."""
from fractions import Fraction as F
from itertools import combinations
from math import comb,gcd,lcm
from confidence import leaves


def tail(n,k,p):
    if k<=0: return F(1)
    if k>n or p==0: return F(0)
    a,b=p.numerator,p.denominator-p.numerator
    term=comb(n,k)*a**k*b**(n-k)
    total=term
    for j in range(k,n):
        term=term*(n-j)*a//((j+1)*b)
        total+=term
    return F(total,p.denominator**n)


def band(n,x,eta,grid=100):
    """Invert two inclusive one-sided tests, rounding out on a finite grid."""
    if not (0<=x<=n and 0<eta<1 and grid>=1): raise ValueError('invalid band arguments')
    points=[F(i,2*grid) for i in range(grid+1)]
    def last_lower():
        low,high=-1,len(points)
        while high-low>1:
            i=(low+high)//2
            if tail(n,x,points[i])<=eta/2: low=i
            else: high=i
        return points[max(0,low)]
    def first_upper():
        low,high=-1,len(points)
        while high-low>1:
            i=(low+high)//2
            if 1-tail(n,x+1,points[i])<=eta/2: high=i
            else: low=i
        return points[min(high,grid)]
    return (1-2*first_upper(),1-2*last_lower())


def pair_bands(sites,alpha=F(1,20),anytime=False,grid=100):
    n=len(sites)
    pairs=list(combinations(range(len(sites[0])),2))
    budget=alpha/len(pairs)
    if anytime: budget/=n*(n+1)
    return {(a,b):band(n,sum(row[a]!=row[b] for row in sites),budget,grid) for a,b in pairs}


def splits(tree):
    """Each child subtree, plus the anchor pendant split, indexes one edge."""
    out=[frozenset({0})]
    def descend(t):
        if isinstance(t,int): return
        for child in t:
            out.append(frozenset(leaves(child)))
            descend(child)
    descend(tree)
    return out


def rows(tree,bands):
    """A x <= log w; a None value of w records an impossible zero upper fidelity."""
    cuts=splits(tree)
    result=[]
    for (a,b),(low,high) in bands.items():
        path=tuple(int((a in side)!=(b in side)) for side in cuts)
        if high==0:
            result.append((tuple(0 for _ in cuts),None))
            continue
        result.append((tuple(-v for v in path),high))
        if low>0: result.append((path,1/low))
    for j in range(len(cuts)):
        result.append((tuple(-int(j==i) for i in range(len(cuts))),F(1)))
    return result


def check_witness(constraints,weights):
    """Exact for rational endpoints; weights maps row indices to positive integers."""
    if not weights or any(int(y)!=y or y<=0 for y in weights.values()): return False
    if any(constraints[i][1] is None for i in weights): return True
    if any(sum(y*constraints[i][0][e] for i,y in weights.items()) for e in range(len(constraints[0][0]))):
        return False
    product=F(1)
    for i,y in weights.items():
        product*=constraints[i][1]**y
    return product<1


def circuit(vectors):
    """Primitive positive dependence if the columns form a positive circuit."""
    size=len(vectors)
    mat=[[F(v[i]) for v in vectors] for i in range(len(vectors[0]))]
    pivots=[]
    for col in range(size):
        rr=len(pivots)
        chosen=next((i for i in range(rr,len(mat)) if mat[i][col]),None)
        if chosen is None: continue
        mat[rr],mat[chosen]=mat[chosen],mat[rr]
        pivot=mat[rr][col]
        mat[rr]=[v/pivot for v in mat[rr]]
        for i in range(len(mat)):
            if i!=rr and mat[i][col]:
                m=mat[i][col]
                mat[i]=[v-m*w for v,w in zip(mat[i],mat[rr])]
        pivots.append(col)
    free=set(range(size))-set(pivots)
    if len(free)!=1: return None
    j=free.pop()
    w=[F(1)]*size
    for row,col in enumerate(pivots): w[col]=-mat[row][j]
    if min(w)<=0: return None
    d=lcm(*(v.denominator for v in w))
    ints=[int(d*v) for v in w]
    g=gcd(*ints)
    return [v//g for v in ints]


def incompatibility(tree,bands):
    """Exact finite decision, exponential fallback; a general-purpose LP is faster for large trees."""
    constraints=rows(tree,bands)
    for i,(_,w) in enumerate(constraints):
        if w is None: return {i:1}
    E=len(constraints[0][0])
    for size in range(2,E+2):
        for idx in combinations(range(len(constraints)),size):
            weights=circuit([constraints[i][0] for i in idx])
            if weights is not None:
                y=dict(zip(idx,weights))
                if check_witness(constraints,y): return y
    return None
