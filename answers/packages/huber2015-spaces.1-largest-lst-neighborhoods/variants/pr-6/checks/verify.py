#!/usr/bin/env python3
"""Explicit-graph LST checks (Python standard library; not part of the proof).

Expand blob-tree constructors, find their actual graph cycles, enumerate every
permitted LST move, and deduplicate using a leaf-label-preserving cactus code.
The move enumerator does not use the published neighborhood-count formula.
"""
from collections import Counter
from itertools import count
import random
L=('L',)
def F(a,b): return ('T',a,b)
def G(*a): return ('G',*a)
def S(k): return G(*([L]*(k-1)))
def grow(c): return F(S(5),S(5)) if c==L else (c[0],grow(c[1]),*c[2:])
SEEDS=[S(4),S(5),F(L,S(5)),F(S(4),S(4)),F(S(4),S(5)),F(S(5),S(5)),G(F(S(4),S(5)),L,L)]
def construct(n):
 q,r=divmod(n-4,7); c=SEEDS[r]
 for _ in range(q): c=grow(c)
 return c
def edge(g,u,v):
 assert u!=v and v not in g[u]
 g[u].add(v);g[v].add(u)
def unedge(g,u,v): g[u].remove(v);g[v].remove(u)
def remove(g,u):
 for v in list(g[u]):g[v].remove(u)
 del g[u]
def clone(g):return {u:set(vs) for u,vs in g.items()}
def expand(c):
 ids=count();g={};labels={}
 def new():
  v=next(ids);g[v]=set();return v
 root=new();labels[root]=0
 def visit(c,p):
  v=new();edge(g,v,p)
  if c==L:labels[v]=len(labels)
  elif c[0]=='T':
   for child in c[1:]:visit(child,v)
  else:
   ring=[v]+[new() for _ in c[1:]]
   for a,b in zip(ring,ring[1:]+ring[:1]):edge(g,a,b)
   for child,port in zip(c[1:],ring[1:]):visit(child,port)
 visit(c,root)
 return g,labels
def cycles(g):
 parents={};depth={};rings=[]
 def dfs(v,p):
  parents[v]=p;depth[v]=0 if p is None else depth[p]+1
  for w in sorted(g[v]):
   if w==p:continue
   if w not in depth:dfs(w,v)
   elif depth[w]<depth[v]:
    ring=[v];u=v
    while u!=w:u=parents[u];ring.append(u)
    rings.append(ring)
 dfs(next(iter(g)),None)
 assert len(depth)==len(g)
 return rings
def inspect(g,labels):
 assert all(len(vs) in (1,3) for vs in g.values())
 assert {v for v in g if len(g[v])==1}==set(labels)
 assert len(set(labels.values()))==len(labels)
 rings=cycles(g);membership={}
 for i,ring in enumerate(rings):
  assert len(ring)>=3
  for v in ring:
   assert v not in membership,'cycles intersect'
   membership[v]=i
 t=sum(len(g[v])==3 and v not in membership for v in g)
 links=sum(u<v and u in membership and v in membership and membership[u]!=membership[v] for u in g for v in g[u])
 return rings,membership,t,links,Counter(map(len,rings)),sum(max(0,len(r)-5) for r in rings)
def key(g,labels):
 rings,member,*_=inspect(g,labels);root=next(v for v in labels if labels[v]==0)
 def enc(v,p):
  if v in labels:return (0,labels[v])
  if v not in member:return (1,tuple(sorted(enc(w,v) for w in g[v] if w!=p)))
  ring=rings[member[v]];i=ring.index(v);rset=set(ring);entries=[]
  for j in range(1,len(ring)):
   w=ring[(i+j)%len(ring)];outside=g[w]-rset
   assert len(outside)==1
   entries.append(enc(next(iter(outside)),w))
  seq=tuple(entries)
  return (2,min(seq,seq[::-1]))
 return enc(next(iter(g[root])),root)
def neighbors(g,labels):
 rings,member,*_=inspect(g,labels);keys=set()
 for u in sorted(g):
  for v in sorted(g[u]):
   if u>=v or len(g[u])!=3 or len(g[v])!=3:continue
   if u in member and v in member:
    if member[u]!=member[v] or len(rings[member[u]])==3:continue
   for a in g[u]-{v}:
    for b in g[v]-{u}:
     if a==b or v in g[a] or u in g[b]:continue
     h=clone(g);unedge(h,u,a);unedge(h,v,b);edge(h,v,a);edge(h,u,b)
     keys.add(key(h,labels))
 for u in sorted(g):
  if len(g[u])!=3 or u in member:continue
  h=clone(g);ns=sorted(g[u]);remove(h,u);ring=list(range(max(g)+1,max(g)+4))
  for v in ring:h[v]=set()
  for a,b in zip(ring,ring[1:]+ring[:1]):edge(h,a,b)
  for a,b in zip(ring,ns):edge(h,a,b)
  keys.add(key(h,labels))
 for ring in rings:
  if len(ring)!=3:continue
  ns=[next(iter(g[v]-set(ring))) for v in ring];assert len(set(ns))==3
  h=clone(g)
  for v in ring:remove(h,v)
  v=max(g)+1;h[v]=set()
  for w in ns:edge(h,v,w)
  keys.add(key(h,labels))
 assert key(g,labels) not in keys
 return keys
def random_code(n,rng):
 if n==1:return L
 if rng.randrange(2)==0:
  m=rng.randrange(1,n);return F(random_code(m,rng),random_code(n-m,rng))
 arity=rng.randrange(2,min(n,7)+1)
 cuts=[0]+sorted(rng.sample(range(1,n),arity-1))+[n]
 return G(*(random_code(b-a,rng) for a,b in zip(cuts,cuts[1:])))
def verify(g,labels,moves=False):
 rings,_,t,l,c,e=inspect(g,labels);n=len(labels);b=len(rings)
 assert n-2==t+sum(len(r)-2 for r in rings)
 assert b<=2*t+l+1
 formula=2*n-6+6*b-5*c[3]-2*c[4]-2*l+t;bound=4*n-10-(n+1)//7
 assert formula<=bound
 assert (formula==bound)==(c[3]==e==l==0 and t==(n+1)//7)
 obstruction=9*c[3]+c[4]+13*e+11*l
 residue=7*((n+1)//7)+5-n
 assert 0<=residue<=6
 assert n+obstruction+3*(2*t+l+1-b)==7*(t+c[3]+2*e+2*l)+5
 assert obstruction<=7*(bound-formula)+residue
 if formula==bound:
  d=2*t+1-b
  assert d in (0,1,2) and c[4]+3*d==residue
 if moves:
  actual=len(neighbors(g,labels));assert actual==formula,(n,actual,formula)
 return formula
def main():
 rows=[]
 for n in range(4,101):
  g,labels=expand(construct(n));assert len(labels)==n
  v=verify(g,labels,n<=18);assert v==4*n-10-(n+1)//7
  if n<=18:rows.append((n,v))
 rng=random.Random(20261129)
 for _ in range(100):
  g,labels=expand(random_code(rng.randrange(3,20),rng));verify(g,labels,True)
 print('Extremizer graphs checked for n=4,...,100.')
 print('Independent distinct-LST-neighbor counts for n=4,...,18:',rows)
 print('100 seeded general cactus graphs passed direct move counts and all bounds.')
if __name__=='__main__':main()
