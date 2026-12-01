from functools import lru_cache
from itertools import combinations
from fractions import Fraction
import math

def table(q,r):
 q=tuple(q);r=tuple(r);leaves=sorted(set(q)|set(r)); qmask=sum(1<<x for x in q);rmask=sum(1<<x for x in r)
 def detect(a,b,labels,mask):
  ia=a&mask;ib=b&mask
  if not ia or not ib:return -1
  assert ia.bit_count()==1 and ib.bit_count()==1
  pair=ia|ib
  # quartet0: 01|23, quartet1:02|13, quartet2:03|12
  for k,j in enumerate([1,2,3]):
   pm=(1<<labels[0])|(1<<labels[j])
   if pair==pm or pair==(mask^pm):return k
  raise ValueError()
 @lru_cache(None)
 def rec(part,x,y):
  n=len(part)
  if x>=0 and y>=0:
   out=[0]*9;out[3*x+y]=math.factorial(n)*math.factorial(n-1)//(2**(n-1));return tuple(out)
  out=[0]*9
  for i,j in combinations(range(n),2):
   a,b=part[i],part[j]
   nx=x if x>=0 else detect(a,b,q,qmask)
   ny=y if y>=0 else detect(a,b,r,rmask)
   np=tuple(sorted([z for k,z in enumerate(part) if k not in (i,j)]+[a|b]))
   new=rec(np,nx,ny)
   for k in range(9):out[k]+=new[k]
  return tuple(out)
 counts=rec(tuple(1<<x for x in leaves),-1,-1)
 total=math.factorial(len(leaves))*math.factorial(len(leaves)-1)//2**(len(leaves)-1)
 assert sum(counts)==total
 return tuple(Fraction(c,total) for c in counts),counts,total,rec.cache_info()
if __name__=='__main__':
 for k in range(4):
  r=list(range(k))+list(range(4,8-k))
  p,c,t,cache=table([0,1,2,3],r)
  print('overlap',k,'N',len(set([0,1,2,3]+r)),'histories',t,cache)
  for i in range(3):print(p[3*i:3*i+3],c[3*i:3*i+3])
