#!/usr/bin/env python3
"""Exact quartet STAR-UPGMA and its numbering profile.

Trees are nested pairs of integers 0,1,2,3; the algorithms use only Fraction.
The output is a distribution because every UPGMA tie is broken uniformly.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from collections import defaultdict

def node(a,b):return tuple(sorted((a,b),key=repr))
@lru_cache(None)
def trees(xs):
 if len(xs)==1:return (xs[0],)
 out=[]
 for mask in range(1,1<<len(xs)):
  A=tuple(x for k,x in enumerate(xs) if mask>>k&1);B=tuple(x for x in xs if x not in A)
  if xs[0] not in A or not B:continue
  for a in trees(A):
   for b in trees(B):out.append(node(a,b))
 return tuple(sorted(out,key=repr))

def leaves(t):return (t,) if isinstance(t,int) else leaves(t[0])+leaves(t[1])
def dist(t):
 out={}
 def rec(t,depth):
  if isinstance(t,int):return
  for i in leaves(t[0]):
   for j in leaves(t[1]):out[tuple(sorted((i,j)))]=[(1,0),(0,1),(0,0)][depth]
  for c in t:rec(c,depth+1)
 rec(t,0);return out
TS=trees((0,1,2,3));DS=[dist(t) for t in TS]
def add(d,e):return {ij:tuple(a+b for a,b in zip(d[ij],e[ij])) for ij in d}
def cd(d,A,B):
 v=[F(0),F(0)]
 for i in leaves(A):
  for j in leaves(B):
   c=d[tuple(sorted((i,j)))];v[0]+=c[0];v[1]+=c[1]
 return tuple(x/(len(leaves(A))*len(leaves(B))) for x in v)
def evala(v,a):return v[0]+v[1]*a
def output(d,a):
 def rec(state):
  if len(state)==1:return {state[0]:F(1)}
  opts=[((i,j),evala(cd(d,state[i],state[j]),a)) for i,j in combinations(range(len(state)),2)]
  best=min(v for ij,v in opts);best=[ij for ij,v in opts if v==best]
  res=defaultdict(F)
  for i,j in best:
   st=[t for k,t in enumerate(state) if k not in (i,j)]+[node(state[i],state[j])]
   for t,p in rec(st).items():res[t]+=p/len(best)
  return dict(res)
 return rec(list(range(4)))
def breaks(d):
 states=[list(range(4))]+[[node(i,j)]+[k for k in range(4) if k not in (i,j)] for i,j in combinations(range(4),2)]
 out={F(0),F(1)}
 for st in states:
  vals=[cd(d,A,B) for A,B in combinations(st,2)]
  for v,w in combinations(vals,2):
   v=tuple(a-b for a,b in zip(v,w))
   if v[1]:
    a=-v[0]/v[1]
    if 0<a<1:out.add(a)
 return sorted(out)

REPRESENTATIVES = (F(0),F(1,4),F(1,2),F(3,5),F(2,3),F(3,4),F(1))

def empirical(trees_in):
    """Sum the half-distance forms; a common positive factor does not alter UPGMA."""
    trees_in=tuple(trees_in)
    if not trees_in:
        raise ValueError("At least one gene tree is required")
    out={ij:(0,0) for ij in DS[0]}
    for t in trees_in:
        if t not in TS:
            raise ValueError("Expected a binary rooted tree on labels 0,1,2,3")
        out=add(out,dist(t))
    return out

def infer_two(t,u):
    """Uniformly dominating two-locus randomized numbering: return its exact law."""
    d=empirical((t,u));out=defaultdict(F)
    for a,w in ((F(1,4),F(1,3)),(F(3,4),F(2,3))):
        for target,p in output(d,a).items():out[target]+=w*p
    return dict(out)

def numbering_profile(trees_in):
    """Complete real-parameter sensitivity profile for a finite quartet sample.

    Every possible first merge is considered when collecting affine comparison
    roots. Within an open interval the full weak order of all scores is fixed.
    Endpoints are evaluated separately, preserving tie-specific output laws.
    """
    d=empirical(trees_in);bs=breaks(d);result=[]
    for j,a in enumerate(bs):
        result.append({"point":a,"law":output(d,a)})
        if j+1<len(bs):
            b=bs[j+1]
            result.append({"open_interval":(a,b),"law":output(d,(a+b)/2)})
    return result

@lru_cache(None)
def root_law(state):
    if len(state)==1:return {state[0]:F(1)}
    result=defaultdict(F);pairs=tuple(combinations(range(len(state)),2))
    for i,j in pairs:
        nxt=tuple(sorted([t for k,t in enumerate(state) if k not in (i,j)]
                         +[node(state[i],state[j])],key=repr))
        for t,p in root_law(nxt).items():result[t]+=p/len(pairs)
    return dict(result)

def caterpillar_law(X,Y):
    result=defaultdict(lambda:0)
    def append(state,w):
        for t,p in root_law(tuple(sorted(state,key=repr))).items():result[t]+=w*p
    append([node(node(0,1),2),3],(1-X)*(1-Y))
    append([node(0,1),2,3],(1-X)*Y)
    append([0,1,2,3],X*Y**3)
    for i,j in combinations(range(3),2):
        k=3-i-j
        append([node(i,j),k,3],X*(Y-Y**3)/2)
        append([node(node(i,j),k),3],X*(2-3*Y+Y**3)/6)
    return dict(result)

def balanced_law(X,Y):
    result=defaultdict(lambda:0)
    for u,p in (([node(0,1)],1-X),([0,1],X)):
        for v,q in (([node(2,3)],1-Y),([2,3],Y)):
            for t,r in root_law(tuple(sorted(u+v,key=repr))).items():result[t]+=p*q*r
    return dict(result)

if __name__=="__main__":
    import json
    result=infer_two(TS[0],TS[10])
    print(json.dumps({repr(t):str(p) for t,p in result.items()},indent=2))
