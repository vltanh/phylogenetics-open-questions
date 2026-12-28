import importlib.util, sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent))
from nj_independent import trees
p=Path(__file__).resolve().parents[1]/'src/count_cones.py'
spec=importlib.util.spec_from_file_location('nj',p); nj=importlib.util.module_from_spec(spec); spec.loader.exec_module(nj)
count=0
for n in range(3,8):
 for ix,t in enumerate(trees(n)):
  graph=nj.adjacency(t);core=nj.internal_skeleton(graph)
  import random
  h=nj.sample_history(core,random.Random(10000*n+ix))
  d=nj.realizing_metric(graph,h)
  labs=set(v for v in graph if len(graph[v])==1)
  for a,b,c in combinations(labs,3):
   x=d[frozenset((a,b))];y=d[frozenset((a,c))];z=d[frozenset((b,c))]
   assert x+y>z and x+z>y and y+z>x
  for a,b,u in nj.cherry_history(graph,h)[0]:
   q={frozenset((i,j)):(len(labs)-2)*d[frozenset((i,j))]-sum(d[frozenset((i,k))] for k in labs if k!=i)-sum(d[frozenset((j,k))] for k in labs if k!=j) for i,j in combinations(labs,2)}
   mins={p for p,z in q.items() if z==min(q.values())}
   assert frozenset((a,b)) in mins
   assert len(mins)==(2 if len(labs)==4 else 1)
   rest=labs-{a,b}
   nd={frozenset((i,j)):d[frozenset((i,j))] for i,j in combinations(rest,2)}
   for i in rest: nd[frozenset((i,u))]=(d[frozenset((i,a))]+d[frozenset((i,b))]-d[frozenset((a,b))])/2
   d=nd;labs=rest|{u}
  count+=1
 print(n,count,flush=True)
print('PASS: strict metric and exact intended unique NJ minima for',count,'independent witness cases')
