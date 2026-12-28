"""Held-out validation on binary characters. Taxon zero roots an unrooted tree representation."""
from functools import cache
from fractions import Fraction as F
from itertools import combinations
from math import comb


def leaves(t):
    return (t,) if isinstance(t,int) else leaves(t[0])+leaves(t[1])


def fork(s,t):
    return (s,t) if min(leaves(s))<min(leaves(t)) else (t,s)


def prune(t,x):
    if isinstance(t,int): return None if t==x else t
    l,r=(prune(v,x) for v in t)
    if l is None: return r
    if r is None: return l
    return fork(l,r)


def attach(t,x,y):
    if isinstance(t,int): return fork(x,y) if t==y else t
    return fork(attach(t[0],x,y),attach(t[1],x,y))


def cherry(t):
    if isinstance(t,int): return None
    for child,other in (t,t[::-1]):
        if isinstance(child,tuple) and all(isinstance(x,int) for x in child):
            return (*child,min(leaves(other)))
    for child in t:
        found=cherry(child)
        if found: return found
    return None


def witnesses(t):
    out=[]
    while len(leaves(t))>2:
        x,y,c=cherry(t)
        out.append((x,y,c,0))
        t=prune(t,x)
    return out


def displays(t,q):
    x,y,c,pivot=q
    assert pivot==0
    if isinstance(t,int): return False
    lt=set(leaves(t))
    return ({x,y}<=lt and c not in lt) or any(displays(a,q) for a in t)


def proposal(sites):
    n=len(sites[0])
    if n<4 or any(len(row)!=n or any(abs(x)!=1 for x in row) for row in sites):
        raise ValueError('signed binary characters on at least four taxa are required')
    corr={(i,j):sum(row[i]*row[j] for row in sites) for i,j in combinations(range(n),2)}
    def prod(a,b,c,d):
        return corr[tuple(sorted((a,b)))]*corr[tuple(sorted((c,d)))]
    def build(taxa):
        if len(taxa)==2: return fork(*taxa)
        def score(pair):
            a,b=pair
            return sum(prod(a,b,c,0)>max(prod(a,c,b,0),prod(a,0,b,c))
                       for c in taxa if c not in pair)
        x,y=max(combinations(taxa,2),key=score)
        return attach(build([i for i in taxa if i!=x]),x,y)
    return build(list(range(1,n)))


@cache
def binomial_tail(n,k,den):
    """P(Bin(n,1/den) >= k), computed as an exact rational."""
    if k==0: return F(1)
    term=comb(n,k)*(den-1)**(n-k)
    total=term
    for j in range(k,n):
        term=term*(n-j)//((j+1)*(den-1))
        total+=term
    return F(total,den**n)


def parsimony_p(sites,q):
    a,b,c,d=q
    counts=[0,0,0]
    for row in sites:
        if row[a]==row[b] and row[c]==row[d] and row[a]!=row[c]: counts[0]+=1
        if row[a]==row[c] and row[b]==row[d] and row[a]!=row[b]: counts[1]+=1
        if row[a]==row[d] and row[b]==row[c] and row[a]!=row[b]: counts[2]+=1
    margin=max(0,counts[0]-max(counts[1:]))
    return binomial_tail(len(sites),margin,4)


def paired_p(sites,q):
    a,b,c,d=q
    pvals=[]
    for i,j,k,l in [(a,c,b,d),(a,d,b,c)]:
        pos=neg=0
        for first,second in zip(sites[::2],sites[1::2]):
            diff=(first[a]*first[b]*second[c]*second[d]-
                  first[i]*first[j]*second[k]*second[l])
            pos+=diff>0
            neg+=diff<0
        pvals.append(binomial_tail(pos+neg,pos,2))
    return max(pvals)


def validate(tree,sites,method='paired'):
    fn={'paired':paired_p,'parsimony':parsimony_p}[method]
    return max(fn(sites,q) for q in witnesses(tree))


def infer(train,validation,alpha=F(1,20),method='paired'):
    tree=proposal(train)
    p=validate(tree,validation,method)
    return (tree if p<=alpha else None),p
