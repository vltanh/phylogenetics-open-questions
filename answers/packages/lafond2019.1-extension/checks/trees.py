from functools import lru_cache
from itertools import combinations, product
@lru_cache(None)
def trees(leaves):
 if len(leaves)==1:return (leaves[0],)
 ans=[]; first=leaves[0]
 for mask in range(1,1<<len(leaves)):
  if mask&1 and mask!=(1<<len(leaves))-1:
   a=tuple(x for i,x in enumerate(leaves) if mask>>i&1); b=tuple(x for i,x in enumerate(leaves) if not mask>>i&1)
   ans.extend((x,y) for x in trees(a) for y in trees(b))
 return tuple(ans)
def prune(t, keep):
 if isinstance(t,int):return t if t in keep else None
 a,b=(prune(x,keep) for x in t)
 return b if a is None else a if b is None else (a,b)
def leaves(t):return {t} if isinstance(t,int) else leaves(t[0])|leaves(t[1])
def triple(t,q):
 t=prune(t,set(q)); a,b=t
 pair=leaves(a) if len(leaves(a))==2 else leaves(b)
 return tuple(sorted(pair))
def quartet(t,q):
 t=prune(t,set(q)); a,b=t
 if len(leaves(a))==2:pair=leaves(a)
 elif len(leaves(b))==2:pair=leaves(b)
 else:
  c=b if len(leaves(b))==3 else a
  pair=leaves(c[0]) if len(leaves(c[0]))==2 else leaves(c[1])
 return tuple(sorted((tuple(sorted(pair)),tuple(sorted(set(q)-pair)))))
