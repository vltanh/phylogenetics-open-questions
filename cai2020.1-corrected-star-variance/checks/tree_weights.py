from functools import lru_cache
from itertools import combinations
from math import comb,factorial
from fractions import Fraction
from history_tables import table
@lru_cache(None)
def trees(labels):
 if len(labels)==1:return [(labels[0],1)]
 ans=[];a=labels[0];others=labels[1:]
 for k in range(len(others)):
  for rest in combinations(others,k):
   left=(a,)+rest;right=tuple(x for x in others if x not in rest)
   for tl,wl in trees(left):
    for tr,wr in trees(right):
     ans.append(((tl,tr),comb(len(labels)-2,len(left)-1)*wl*wr))
 return ans

def taxa(t):
 return {t} if isinstance(t,int) else taxa(t[0])|taxa(t[1])
def outcome(t,q):
 q=set(q);a=min(q);remain=sorted(q-{a})
 def candidates(t):
  if isinstance(t,int):return []
  s=taxa(t)&q
  return ([s] if len(s)==2 else [])+candidates(t[0])+candidates(t[1])
 classes=[]
 for p in candidates(t):
  if a not in p:p=q-p
  classes.append(remain.index(next(iter(p-{a}))))
 assert classes and len(set(classes))==1
 return classes[0]
for k in range(4):
 n=8-k;q=(0,1,2,3);r=tuple(range(k))+tuple(range(4,8-k))
 counts=[0]*9
 for t,w in trees(tuple(range(n))):
  counts[3*outcome(t,q)+outcome(t,r)]+=w
 p,c,total,_=table(q,r)
 assert counts==list(c)
 print('PASS overlap',k,'rooted trees',len(trees(tuple(range(n)))),'counts',counts)
