from itertools import combinations,product
from functools import lru_cache
import sys
@lru_cache(None)
def trees(S):
 if len(S)==1:return (S[0],)
 ans=[];a=S[0];R=S[1:]
 for k in range(len(R)):
  for B in combinations(R,k):
   A=tuple(sorted((a,)+B)); C=tuple(x for x in S if x not in A)
   for L in trees(A):
    for Rr in trees(C):ans.append((L,Rr))
 return tuple(ans)
def leaves(t):
 if isinstance(t,int):return {t}
 return leaves(t[0])|leaves(t[1])
def clades(t):
 if isinstance(t,int):return []
 return [leaves(t)]+clades(t[0])+clades(t[1])
def data(n):
 supp=list(combinations(range(n),4)); ts=trees(tuple(range(n-1)));bits=[0]*(3*len(supp));val=[]
 for i,t in enumerate(ts):
  cls=clades(t); rr=[]
  for j,S in enumerate(supp):
   for C in cls:
    A=tuple(x for x in S if x in C);B=tuple(x for x in S if x not in C)
    if len(A)==len(B)==2:
     if S[0] not in A:A,B=B,A
     v=S.index(A[1])-1;bits[3*j+v]|=1<<i;rr.append(v);break
   else:raise Exception(S,t)
  val.append(rr)
 return supp,bits,ts,val
if __name__=='__main__':
 n=int(sys.argv[1]);k=int(sys.argv[2]);supp,bits,ts,vals=data(n);m=len(supp)
 print(n,m,len(ts),flush=True)
 nodes=0;found=0
 for missing in combinations(range(m),k):
  if k==1 and missing!=(0,):continue
  assigned=[];choices=[3*i for i in range(m) if i not in missing]
  def go(i,good):
   global nodes,found
   nodes+=1
   if i==len(choices):
    if not good:
     print('FOUND',missing,[divmod(q,3) for q in assigned],flush=True);found+=1;return True
    return False
   x=choices[i]
   for q in range(x,x+3):
    b=bits[q]
    if any(not(b&bits[p]&bits[r]) for p,r in combinations(assigned,2)):continue
    assigned.append(q)
    if go(i+1,good&b):return True
    assigned.pop()
   return False
  if go(0,(1<<len(ts))-1):break
 print('nodes',nodes,'found',found)
