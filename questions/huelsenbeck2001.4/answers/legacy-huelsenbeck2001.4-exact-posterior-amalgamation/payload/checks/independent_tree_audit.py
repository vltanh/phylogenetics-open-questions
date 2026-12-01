from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations
from random import Random
import math

@lru_cache(None)
def trees(labels):
 if len(labels)==1:return (labels[0],)
 x=set(labels);a=min(x);ans=[]
 for k in range(1,len(x)):
  for l in combinations(sorted(x),k):
   if a not in l:continue
   for L in trees(tuple(l)):
    for R in trees(tuple(sorted(x-set(l)))):ans.append((L,R))
 return tuple(ans)
def restrict(t,labels):
 if isinstance(t,int):return t if t in labels else None
 l,r=(restrict(c,labels) for c in t)
 if l is None:return r
 if r is None:return l
 def leaves(x):return {x} if isinstance(x,int) else leaves(x[0])|leaves(x[1])
 return (l,r) if min(leaves(l))<min(leaves(r)) else (r,l)
def marginal(p,f):
 out={}
 for t,v in p.items():out[f(t)]=out.get(f(t),F(0))+v
 return out
A=(0,1,2,3);B=(0,1,2,4);S=(0,1,2)
left=trees(A);right=trees(B);full=trees((0,1,2,3,4));core=trees(S)
fibres={}
for t in full:fibres.setdefault((restrict(t,A),restrict(t,B)),[]).append(t)
for a in left:
 for b in right:
  assert ((a,b) in fibres)==(restrict(a,S)==restrict(b,S))
rng=Random(19783)
kl=lambda p,q:sum(float(v)*math.log(float(v/q[t])) for t,v in p.items() if v)
for case in range(100):
 raw=[[rng.randrange(0 if case%2 else 1,7) for t in ts] for ts in (left,right)]
 if any(sum(a)==0 for a in raw):continue
 P=[dict(zip(ts,[F(a,sum(w)) for a in w])) for ts,w in zip((left,right),raw)]
 overlap=[marginal(p,lambda t:restrict(t,S)) for p in P]
 w=(F(2,5),F(3,5));bar={s:sum(w[i]*overlap[i][s] for i in range(2)) for s in core}
 Q=[]
 for i,ts in enumerate((left,right)):
  q={t:F(0) for t in ts}
  for s in core:
   if overlap[i][s]:
    for t in ts:
     if restrict(t,S)==s:q[t]=bar[s]*P[i][t]/overlap[i][s]
   else:q[next(t for t in ts if restrict(t,S)==s)]=bar[s]
  Q.append(q)
 qfull={t:F(0) for t in full}
 for (a,b),extensions in fibres.items():
  s=restrict(a,S)
  if bar[s]:qfull[extensions[0]]+=Q[0][a]*Q[1][b]/bar[s]
 assert sum(qfull.values())==1
 assert marginal(qfull,lambda t:restrict(t,A))==Q[0]
 assert marginal(qfull,lambda t:restrict(t,B))==Q[1]
 objective=sum(float(w[i])*kl(P[i],Q[i]) for i in range(2))
 js=sum(float(w[i])*kl(overlap[i],bar) for i in range(2))
 assert abs(objective-js)<1e-12
print('PASS',len(full),'rooted binary global trees;',len(fibres),'compatible local pairs; 100 exact gluing/JS checks')
