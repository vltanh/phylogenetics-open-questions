#!/usr/bin/env python3
"""Exact rooted-history derivation of the five-taxon clade map.

Run this file to print the caterpillar table. Pass --shape pseudo to inspect
the other shape in the original question; its ideal is now settled by the
polynomial-chart proof in PseudoModel and PseudoKernel.
The independent partition/event calculation is in verify.py.
"""
import argparse
import sympy as s
from functools import lru_cache
from collections import defaultdict,Counter
from itertools import combinations
x,y,z=s.symbols('x y z')

def canon(a,b): return tuple(sorted((a,b),key=str))
@lru_cache(None)
def forests_after(f,j):
 if j==0:return {f:1}
 ans=Counter()
 for a,b in combinations(range(len(f)),2):
  ff=tuple(sorted([f[i] for i in range(len(f)) if i not in (a,b)]+[canon(f[a],f[b])],key=str))
  for r,v in forests_after(ff,j-1).items():ans[r]+=v
 return dict(ans)

def seqprob(k,j,q):
 lam=lambda i:s.Integer(i*(i-1)//2)
 return s.Add(*[q**lam(i)/s.prod(lam(r)-lam(i) for r in range(j,k+1) if r!=i) for i in range(j,k+1)])

def evolve(dist,q):
 out=defaultdict(lambda:s.Integer(0))
 for f,p in dist.items():
  k=len(f)
  for j in range(1,k+1):
   w=seqprob(k,j,q)
   if not w:continue
   for ff,m in forests_after(f,k-j).items():out[ff]+=p*w*m
 return {f:s.expand(p) for f,p in out.items()}

def process(st):
 if isinstance(st,int):return {(st,):s.Integer(1)}
 a,b,q=st
 da,db=process(a),process(b)
 ds=defaultdict(lambda:s.Integer(0))
 for fa,pa in da.items():
  for fb,pb in db.items():ds[tuple(sorted(fa+fb,key=str))]+=pa*pb
 return evolve(ds,q)

def clades(t):
 if isinstance(t,int): return set(),1<<t
 ca,ma=clades(t[0]);cb,mb=clades(t[1]);return ca|cb|{ma|mb},ma|mb

def make(st):
 dist=process(st)
 ans=defaultdict(lambda:s.Integer(0))
 for f,p in dist.items():
  assert len(f)==1
  c,_=clades(f[0])
  for m in c:
   if m.bit_count()<5:ans[m]+=p
 ans={m:s.expand(p) for m,p in sorted(ans.items())}
 assert s.expand(sum(dist.values()))==1
 return ans

if __name__=='__main__':
 parser=argparse.ArgumentParser(description=__doc__)
 parser.add_argument('--shape',choices=('cat','pseudo','both'),default='cat')
 args=parser.parse_args()
 for name,st in [('cat',((((0,1,x),2,y),3,z),4,0)),('pseudo',(((0,1,x),(3,4,y),z),2,0))]:
  if args.shape not in (name,'both'):continue
  p=make(st)
  mon=sorted(set(m for v in p.values() for m in s.Poly(v,x,y,z).monoms()))
  mat=s.Matrix([[s.Poly(v,x,y,z).coeff_monomial(m) for m in mon] for v in p.values()])
  print(name,'rows',len(p),'monomials',len(mon),'rank',mat.rank(),flush=True)
  print(mon,flush=True)
  print('affine-relation dimension',len(mat.T.nullspace()),flush=True)
  print('coefficient-column nullspace',mat.nullspace(),flush=True)
  for m,v in p.items():print(''.join('ABCDE'[i] for i in range(5) if m>>i&1),':',v,flush=True)
