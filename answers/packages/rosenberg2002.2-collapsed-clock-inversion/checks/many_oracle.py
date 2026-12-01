#!/usr/bin/env python3
"""Independent exact compressed-count coalescent oracle.

Each state records the numbers of pure A, B and C lineages before the first
mixed event. Pair multiplicities determine every transition. Backward finite
phase integration uses exponential sums; no family-specific formula is used.
"""
from fractions import Fraction as Q
from functools import lru_cache
from collections import defaultdict

def c2(i): return i*(i-1)//2

def within(st):
  for i,n in enumerate(st):
    if n>1:
      t=list(st); t[i]-=1
      yield tuple(t),c2(n)

@lru_cache(None)
def root(st):
  i,j,k=st; rate=c2(i+j+k)
  ac,bc=Q(i*k,rate),Q(j*k,rate)
  for t,a in within(st):
    p,q=root(t);ac+=Q(a,rate)*p;bc+=Q(a,rate)*q
  return ac,bc

def add(p,key,v):
  p[key]+=v
  if not p[key]: del p[key]

@lru_cache(None)
def internal(st):
  i,j,k=st; lam=c2(i+j)+c2(k)
  out=[]
  for k1,r1 in enumerate(root(st)):
    p=defaultdict(Q);p[lam]=r1
    for t,a in within(st):
      for r,c in internal(t)[k1].items():
        assert lam!=r,(st,t,lam,r)
        v=c*Q(a,lam-r)
        add(p,r,v);add(p,lam,-v)
    out.append(dict(p))
  return tuple(out)

@lru_cache(None)
def terminal(st):
  lam=sum(c2(i) for i in st);out=[]
  for k1,f in enumerate(internal(st)):
    p=defaultdict(Q)
    for b,c in f.items():add(p,(lam,b),c)
    for t,a in within(st):
      for (r,b),c in terminal(t)[k1].items():
        assert lam!=r,(st,t,lam,r)
        v=c*Q(a,lam-r)
        add(p,(r,b),v);add(p,(lam,b),-v)
    out.append(dict(p))
  return tuple(out)



def oracle(x, y, allocation):
    ac, bc = (sum((c*x**i*y**j for (i,j), c in p.items()), Q())
              for p in terminal(tuple(allocation)))
    return 1-ac-bc, ac, bc
