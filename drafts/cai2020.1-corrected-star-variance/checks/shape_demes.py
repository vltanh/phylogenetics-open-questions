from functools import lru_cache
from fractions import Fraction as Q
from math import comb

LEAF = ()
def tree(a, b): return tuple(sorted((a, b), key=repr))
def forest(xs): return tuple(sorted(xs, key=repr))
def merge(xs, i, j):
    return forest([x for k,x in enumerate(xs) if k not in (i,j)]+[tree(xs[i],xs[j])])

@lru_cache(None)
def cherries(t):
    if t == LEAF: return 0
    a,b=t
    return int(a==LEAF and b==LEAF)+cherries(a)+cherries(b)

def balanced(t):
    a,b=t
    extra=0
    if a==LEAF and b!=LEAF: extra=int(LEAF in b)
    if b==LEAF and a!=LEAF: extra=int(LEAF in a)
    return int(cherries(t)+extra==3)

@lru_cache(None)
def eventual(xs):
    if len(xs)==1: return Q(balanced(xs[0]))
    return sum((eventual(merge(xs,i,j)) for i in range(len(xs)) for j in range(i+1,len(xs))),Q(0))/comb(len(xs),2)

@lru_cache(None)
def during(a,b):
    q=comb(len(a),2)+comb(len(b),2)
    if not q: return ((0,eventual(forest(a+b))),)
    out={q:eventual(forest(a+b))}
    successors=[]
    for xs,other,left in ((a,b,True),(b,a,False)):
        for i in range(len(xs)):
            for j in range(i+1,len(xs)):
                nx=merge(xs,i,j)
                successors.append(during(nx,other) if left else during(other,nx))
    for terms in successors:
        for lam,c in terms:
            assert lam < q
            val=c/(q-lam)
            out[lam]=out.get(lam,Q(0))+val
            out[q]-=val
    return tuple(sorted((lam,c) for lam,c in out.items() if c))

def main():
    n=6; total={}
    print('star', eventual((LEAF,)*n))
    for a in range(n+1):
        terms=during((LEAF,)*a,(LEAF,)*(n-a))
        print('split',a,n-a,terms)
        for lam,c in terms:
            total[lam]=total.get(lam,Q(0))+Q(comb(n,a),2**n)*c
    total={k:v for k,v in total.items() if v}
    print('mixture coefficients (x=e^-T)',total)
    for x in [Q(0),Q(1,2),Q(1,4),Q(1,10),Q(1)]:
        b=sum((v*x**k for k,v in total.items()),Q(0))
        print('x',x,'balanced',b,'rho2',(1+b)/5,'star minus balanced',Q(1,5)-b)
    print('cache',eventual.cache_info(),during.cache_info())
if __name__=='__main__': main()
