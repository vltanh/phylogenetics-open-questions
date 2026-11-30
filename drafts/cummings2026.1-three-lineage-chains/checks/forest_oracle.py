from fractions import Fraction as Q
from collections import defaultdict
from functools import lru_cache
from itertools import product,combinations

def node(a,b):return tuple(sorted((a,b),key=repr))
def forest(v):return tuple(sorted(v,key=repr))
def count_probs(n,x):
 if n==0:return {0:Q(1)}
 if n==1:return {1:Q(1)}
 if n==2:return {2:x,1:1-x}
 if n==3:return {3:x**3,2:Q(3,2)*(x-x**3),1:1-Q(3,2)*x+Q(1,2)*x**3}
 if n==4:return {4:x**6,3:2*x**3-2*x**6,2:Q(9,5)*x-3*x**3+Q(6,5)*x**6,1:1-Q(9,5)*x+x**3-Q(1,5)*x**6}
 raise ValueError(n)
@lru_cache(None)
def coal(F,x):
 d={F:Q(1)};out=defaultdict(Q);p=count_probs(len(F),x)
 for k in range(len(F),0,-1):
  for f,w in d.items():out[f]+=p[k]*w
  nxt=defaultdict(Q)
  if k>1:
   for f,w in d.items():
    for i,j in combinations(range(k),2):nxt[forest([v for h,v in enumerate(f) if h not in (i,j)]+[node(f[i],f[j])])]+=w/Q(k*(k-1),2)
  d=nxt
 if not F:out[F]=Q(1)
 return dict(out)
@lru_cache(None)
def cycle(F,g,x,y):
 out=defaultdict(Q)
 for bits in product([0,1],repeat=len(F)):
  A=forest(v for v,b in zip(F,bits) if b==0);B=forest(v for v,b in zip(F,bits) if b==1)
  w=g**len(A)*(1-g)**len(B)
  for fa,pa in coal(A,x).items():
   for fb,pb in coal(B,y).items():out[forest(fa+fb)]+=w*pa*pb
 return dict(out)
def compose(F,C,D):
 out=defaultdict(Q)
 for f,p in cycle(F,*C).items():
  for h,q in cycle(f,*D).items():out[h]+=p*q
 return dict(out)
if __name__=='__main__':
 F=(0,1,2,3);C=(Q(1,2),Q(1,2),Q(1,2));D=(Q(1,2),Q(1,4),Q(3,4))
 u=compose(F,C,D);v=compose(F,D,C)
 print('sum',sum(u.values()),sum(v.values()))
 for f in sorted(u,key=repr):
  if u[f]!=v[f]:print(f,u[f],v[f],u[f]-v[f])

@lru_cache(None)
def finish(F):
    """Complete a labelled rooted forest in the infinite ancestral population."""
    if len(F)==1: return {F[0]:Q(1)}
    out=defaultdict(Q)
    for i,j in combinations(range(len(F)),2):
        nxt=forest([v for h,v in enumerate(F) if h not in (i,j)]+[node(F[i],F[j])])
        for t,w in finish(nxt).items():out[t]+=w/Q(len(F)*(len(F)-1),2)
    return dict(out)

def leaves(t):
    return frozenset([t]) if isinstance(t,int) else leaves(t[0])|leaves(t[1])

def unrooted_quintet(t):
    """Two size-two sides of the internal unrooted splits, obtained by root suppression."""
    U=leaves(t); splits=set()
    def visit(v):
        S=leaves(v)
        if len(S)==2:splits.add(tuple(sorted(S)))
        if len(S)==3:splits.add(tuple(sorted(U-S)))
        if isinstance(v,tuple):visit(v[0]);visit(v[1])
    visit(t)
    assert len(splits)==2
    return tuple(sorted(splits))

def apply(law,operator):
    out=defaultdict(Q)
    for F,p in law.items():
        for G,q in operator(F).items():out[G]+=p*q
    return dict(out)

def actual_quintets(C,D):
    """All internal edge probabilities are 1/2; cycle order runs backward in time.
    Four-clade (((A,B),C),D), followed by C, spacer, D, stem, then outgroup E.
    """
    half=Q(1,2)
    law=coal((0,1),half)
    law=apply({forest(F+(2,)):p for F,p in law.items()},lambda F:coal(F,half))
    law=apply({forest(F+(3,)):p for F,p in law.items()},lambda F:coal(F,half))
    assert law[(0,1,2,3)]==Q(1,1024)
    for op in [lambda F:cycle(F,*C),lambda F:coal(F,half),
               lambda F:cycle(F,*D),lambda F:coal(F,half)]:law=apply(law,op)
    out=defaultdict(Q)
    for F,p in law.items():
        for t,q in finish(forest(F+(4,))).items():out[unrooted_quintet(t)]+=p*q
    assert len(out)==15 and sum(out.values())==1
    return dict(out)
