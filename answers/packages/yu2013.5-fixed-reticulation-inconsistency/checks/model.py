from functools import lru_cache
from itertools import combinations,product
from fractions import Fraction as F
from collections import defaultdict

def canon(a,b):return tuple(sorted((a,b),key=repr))
@lru_cache(None)
def trees(labels):
 if len(labels)==1:return [labels[0]]
 ans=[]; first=labels[0]
 for k in range(len(labels)-1):
  for s in combinations(labels[1:],k):
   A=(first,)+s;B=tuple(x for x in labels if x not in A)
   for a in trees(A):
    for b in trees(B):ans.append(canon(a,b))
 return ans

def graph(t):
 E=[];label=[]
 def visit(t):
  if isinstance(t,int):return t
  a,b=map(visit,t);v=4+len(label);label.append(v);E.extend([(v,a),(v,b)]);return v
 r=visit(t);return tuple(sorted(E)),r

def topo(E):
 V=set(sum(([u,v] for u,v in E),[]));done=set();out=[]
 while len(done)<len(V):
  ready=[v for v in V-done if all(w in done for u,w in E if u==v)]
  if not ready:return None
  out+=ready;done.update(ready)
 return out

def tc(E):
 return all(any(sum(w==b for a,w in E)==1 for a,b in E if a==v) for v in set(a for a,b in E))
def normal(E):
 for edge in E:
  seen={edge[0]}
  while True:
   ns=seen|{b for a,b in E if (a,b)!=edge and a in seen}
   if ns==seen:break
   seen=ns
  if edge[1] in seen:return False
 return True

def networks():
 seen=set()
 for t in trees(tuple(range(4))):
  E,r=graph(t)
  for e in E:
   for f in E:
    if e==f:continue
    u,v=e;a,b=f;D=7;H=8
    N=tuple(sorted([x for x in E if x not in (e,f)]+[(u,D),(D,v),(a,H),(H,b),(D,H)]))
    if topo(N) is None or not tc(N) or not normal(N):continue
    # dedup isomorphic internal nodes by descendant recursion retaining DAG identities
    key=(N,r)
    if key not in seen:seen.add(key);yield N,r

@lru_cache(None)
def finish_p(k,j,x):
 rates=[m*(m-1)//2 for m in range(k,k-j-1,-1)];s=F(0)
 for i,rate in enumerate(rates):
  den=1
  for h,other in enumerate(rates):
   if i!=h:den*=other-rate
  s+=x**rate/den
 return s

def sortlin(L):return tuple(sorted(L,key=repr))
@lru_cache(None)
def transitions(L,x):
 paths={L:1};ans=defaultdict(F);k=len(L)
 if not k:return (((),F(1)),)
 for j in range(k):
  p=finish_p(k,j,x)
  for state,mult in paths.items():ans[state]+=p*mult
  nxt=defaultdict(int)
  for state,mult in paths.items():
   for a,b in combinations(range(len(state)),2):
    new=sortlin([l for i,l in enumerate(state) if i not in (a,b)]+[canon(state[a],state[b])]);nxt[new]+=mult
  paths=nxt
 return tuple((s,p) for s,p in ans.items() if p)

@lru_cache(None)
def genecosts(t):
 def mask(t):return 1<<t if isinstance(t,int) else mask(t[0])|mask(t[1])
 pairs={}
 def visit(t):
  if isinstance(t,int):return
  a,b=map(mask,t);pairs[frozenset((a,b))]=a|b;visit(t[0]);visit(t[1])
 visit(t)
 @lru_cache(None)
 def close(L):
  out={L}
  for a,b in combinations(range(len(L)),2):
   p=pairs.get(frozenset((L[a],L[b])))
   if p:
    new=tuple(sorted([v for i,v in enumerate(L) if i not in (a,b)]+[p]));out.update(close(new))
  return out
 return close

def dc(N,r,t):
 V=topo(N);init=[()]*9
 for v in range(4):init[v]=(1<<v,)
 states={tuple(init):0};close=genecosts(t)
 for v in V:
  if v==r:continue
  par=[u for u,w in N if w==v];nxt={}
  for S,cost in states.items():
   L=S[v]
   split=[(L,)] if len(par)==1 else [(tuple(a for i,a in enumerate(L) if i in idx),tuple(a for i,a in enumerate(L) if i not in idx)) for z in range(len(L)+1) for idx in combinations(range(len(L)),z)]
   for parts in split:
    for outs in product(*(close(P) for P in parts)):
     T=list(S);T[v]=();c=cost
     for p,O in zip(par,outs):T[p]=tuple(sorted(T[p]+O));c+=max(0,len(O)-1)
     key=tuple(T)
     if key not in nxt or c<nxt[key]:nxt[key]=c
  states=nxt
 return min(states.values())

def distribution(N,r,x,gamma=F(1,2)):
 V=topo(N);init=[()]*9
 for v in range(4):init[v]=(v,)
 states={tuple(init):F(1)}
 for v in V:
  if v==r:continue
  par=[u for u,w in N if w==v];nxt=defaultdict(F)
  for S,prob in states.items():
   L=S[v]
   split=[((L,),F(1))] if len(par)==1 else [((tuple(a for i,a in enumerate(L) if i in idx),tuple(a for i,a in enumerate(L) if i not in idx)),gamma**z*(1-gamma)**(len(L)-z)) for z in range(len(L)+1) for idx in combinations(range(len(L)),z)]
   for parts,ps in split:
    for outs in product(*(transitions(P,x if not isinstance(x,dict) else x[(p,v)]) for P,p in zip(parts,par))):
     T=list(S);T[v]=();q=prob*ps
     for p,(O,pp) in zip(par,outs):T[p]=sortlin(T[p]+O);q*=pp
     nxt[tuple(T)]+=q
  states=nxt
 out=defaultdict(F)
 for S,prob in states.items():
  for L,p in transitions(S[r],F(0)):
   assert len(L)==1
   out[L[0]]+=prob*p
 assert sum(out.values())==1
 return out
