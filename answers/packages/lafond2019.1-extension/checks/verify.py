from trees import trees,quartet,leaves
from itertools import combinations
from math import comb
def cat(ls):
 t=ls[0]
 for x in ls[1:]:t=(t,x)
 return t

def weight(n):
 qs=list(combinations(range(n),4)); W={q:[0,0,0] for q in qs}; covered=set(); M=comb(n,4)+1
 for i in range(1,n-3):
  for j,q in enumerate(combinations((0,i,i+1,i+2,i+3),4)):
   covered.add(q); bad=1+[0,1,0,0,1][j]
   W[q][3-bad]+=M; W[q][bad]-=5*M
 for q in qs:
  if q not in covered:W[q]=[0,1,-1]
 return W

def patterns(q):
 a,b,c,d=q
 return [((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))]

def signed_gadget(q,rest,j):
 a,b,c,d=q
 if j==1:b,c=c,b
 elif j==2:b,d=d,b
 plus=[(a,(b,(c,d))),(((a,b),c),d),(((a,b),d),c)]
 minus=[((a,b),(c,d)),((a,(b,c)),d),((a,(b,d)),c)]
 return [( (t,cat(rest)) if rest else t,s) for ts,s in [(plus,1),(minus,-1)] for t in ts]

def run(n,profile=False):
 W=weight(n); qs=list(W); pat={q:patterns(q) for q in qs}; uni=list((t,n-1) for t in trees(tuple(range(n-1))))
 V=[tuple(pat[q].index(quartet(t,q)) for q in qs) for t in uni]
 scores=[sum(W[q][v[j]] for j,q in enumerate(qs)) for v in V]
 top=max(scores); best=[v for v,s in zip(V,scores) if s==top]
 assert best==[(0,)*len(qs)],(n,best)
 assert all(sorted(v)[1]==v[0] and len(set(v))==3 for v in W.values())
 out={'n':n,'trees':len(uni),'gap':top-max(s for s in scores if s!=top),'quartets':len(qs),'all_unique_second':True}
 if profile:
  index={v:i for i,v in enumerate(V)}; coeff=[0]*len(uni)
  for q in qs:
   v=W[q]
   for j in range(3):
    if v[j]:
     for t,s in signed_gadget(q,[x for x in range(n) if x not in q],j):
      vec=tuple(pat[qq].index(quartet(t,qq)) for qq in qs)
      coeff[index[vec]]+=v[j]*s
  assert sum(coeff)==0
  for j,q in enumerate(qs):
   actual=[sum(c for v,c in zip(V,coeff) if v[j]==k) for k in range(3)]
   assert actual==[3*x-sum(W[q]) for x in W[q]],(q,actual,W[q])
  base=1-min(coeff); counts=[c+base for c in coeff]; assert min(counts)>0
  for j,q in enumerate(qs):
   actual=[sum(c for v,c in zip(V,counts) if v[j]==k) for k in range(3)]
   assert [a-b for a,b in zip(actual,[3*x-sum(W[q]) for x in W[q]])] == [sum(counts)//3]*3
  out.update(profile_size=sum(counts),min_multiplicity=min(counts),support=len(counts),base=base)
 print(out,flush=True)
if __name__=='__main__':
 for n in range(5,9):run(n,profile=n<=7)
