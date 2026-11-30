#!/usr/bin/env python3
"""Independent exact audits. Only Python's standard library is required."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path
import json
from model import trees, graph, dc, distribution, tc, normal, topo

TRUE=((4,3),(4,8),(5,4),(5,7),(6,0),(6,5),(7,1),(7,8),(8,2))
RIVAL=((4,2),(4,8),(5,1),(5,4),(6,5),(6,7),(7,0),(7,8),(8,3))
TRUE_COST=[0,0,1,1,2,1,1,3,3,2,3,3,1,3,3]
RIVAL_COST=[0,1,1,1,2,0,1,2,2,2,2,1,1,2,1]
TS=trees(tuple(range(4)))

@lru_cache(None)
def paths(E,u,v):
 ans=[()] if u==v else []
 for a,b in E:
  if a==u:ans.extend(((a,b),)+p for p in paths(E,b,v))
 return tuple(ans)

def literal_score(E,t):
 GE,_=graph(t);best=54;checked=0;witness=None
 for ass in product(range(9),repeat=3):
  mapping=list(range(4))+list(ass)
  P=[paths(E,mapping[a],mapping[b]) for a,b in GE]
  for routes in product(*P):
   counts=Counter(e for p in routes for e in p)
   cost=sum(max(counts[e]-1,0) for e in E);checked+=1
   if cost<best:best=cost;witness=(ass,routes)
 return best,checked,witness

def gene_mask(t):return 1<<t if isinstance(t,int) else gene_mask(t[0])|gene_mask(t[1])
def gene_clades(t):return set() if isinstance(t,int) else gene_clades(t[0])|gene_clades(t[1])|{gene_mask(t)}

def cluster_score(E,t):
 par=[a for a,b in E if b==8];scores=[]
 for chosen in par:
  es=tuple((a,b) for a,b in E if b!=8 or a==chosen)
  def desc(v):
   if v<4:return 1<<v
   z=0
   for a,b in es:
    if a==v:z|=desc(b)
   return z
  scores.append(sum(max(desc(b).bit_count()-sum(c&desc(b)==c for c in gene_clades(t))-1,0) for a,b in es))
 return min(scores)

def closed_gap(x,y,g):
 return g*(1-x)*(1-y)+x*y**3/3-x*y/2+2*x/3+y-1

def run():
 counts=[];cert=[]
 for E,expected,rank in [(TRUE,TRUE_COST,[0,1,2,3,5,7,8,6,4]),(RIVAL,RIVAL_COST,[0,1,2,3,5,6,8,7,4])]:
  assert len(E)==9 and len(set(E))==9 and tc(E) and normal(E) and topo(E)
  assert all(rank[a]>rank[b] for a,b in E)
  indeg=Counter(b for a,b in E);outdeg=Counter(a for a,b in E)
  assert indeg[6]==0 and outdeg[6]==2
  assert all((indeg[v],outdeg[v])==(1,0) for v in range(4))
  assert sorted(v for v in range(9) if indeg[v]==2)==[8]
  for t,want in zip(TS,expected):
   got,n,cert0=literal_score(E,t)
   assert got==dc(E,6,t)==cluster_score(E,t)==want,(E,t,got,want)
   counts.append(n);cert.append(cert0)
 delta=[a-b for a,b in zip(TRUE_COST,RIVAL_COST)]
 # Finite dimensional polynomial identity checked at a tensor interpolation grid:
 # degrees <=1 in x and gamma, <=3 in y. Formula also derived in the paper.
 grids=list(product([F(0),F(1)],[F(0),F(1,3),F(2,3),F(1)],[F(0),F(1)]))
 for x,y,g in grids:
  ex={e:x for e in TRUE};ex[(6,5)]=y;p=distribution(TRUE,6,ex,g)
  assert sum(p.values())==1 and all(z>=0 for z in p.values())
  assert sum(p[t]*d for t,d in zip(TS,delta))==closed_gap(x,y,g)
 # Exact positive-length witness, and every inheritance mixture endpoint.
 ex={e:F(9,10) for e in TRUE};p=distribution(TRUE,6,ex,F(1,2))
 nums=[1729,1729,1329,2271,1971,2271,1542,729,729,1242,729,729,1542,729,729]
 assert [p[t] for t in TS]==[F(k,20000) for k in nums]
 masses=defaultdict(F)
 for t,d in zip(TS,delta):masses[d]+=p[t]
 assert dict(masses)=={-1:F(1729,20000),0:F(11626,20000),1:F(5187,20000),2:F(1458,20000)}
 assert sum(masses[d]*F(2)**(-d) for d in masses)==F(9021,10000)
 assert sum(p[t]*d for t,d in zip(TS,delta))==F(3187,10000)
 # Exact independent finite-sample distribution, testing the exponential bound.
 law={0:F(1)}
 for m in range(1,41):
  new=defaultdict(F)
  for a,pa in law.items():
   for b,pb in masses.items():new[a+b]+=pa*pb
  law=new;failure=sum(v for d,v in law.items() if d<=0)
  assert failure<=F(9021,10000)**m
 # Literal four-taxon probability encoding used by the Lean modules.
 codes=[sum(2**c for c in gene_clades(t) if c!=15) for t in TS]
 assert codes==[20480,16448,17408,4104,1056,576,192,136,160,3072,2056,2560,12288,8224,8704]
 out=dict(cost_entries=30,valid_history_counts=counts,valid_histories=sum(counts),
          polynomial_grid_points=len(grids),tail_lengths=40,
          witness_gap='3187/10000',uniform_box_gap='(19+16*gamma)/256',
          witness_tilt='9021/10000',lean_compilation='not run')
 print(json.dumps(out,indent=2))
 if '--write' in __import__('sys').argv:
  Path(__file__).with_name('verification.json').write_text(json.dumps(out,indent=2)+'\n')

if __name__=='__main__':run()
