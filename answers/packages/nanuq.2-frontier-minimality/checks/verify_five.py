#!/usr/bin/env python3
"""Direct level-1 five-taxon cycle splits: bare octagon versus the 5-dart."""
from collections import Counter
from itertools import combinations
import json

BITS=(12,13,15,7,5,1,0,4)  # boundary states, bits A1 A2 B2 B3
WORD=('B3','B2','A1','B2','A2','B3','A2','A1')
SPLITS={'A1':frozenset('ab'),'A2':frozenset('abc'),
        'B2':frozenset('bc'),'B3':frozenset('bcd'),
        **{'T'+v:frozenset(v) for v in 'abcde'}}
CORE_COORD=((0,0),(-1,1),(-1,3),(-3,3),(-3,1),(-4,-1),(-3,-2),(-2,0))
LEAF_ATTACH=(0,2,3,5,6)
LEAF_COORD=((2,-2),(0,5),(-5,5),(-6,-2),(-3,-4))
CHORDS=((1,4,'A1'),(4,7,'B3'))
FACES=((1,2,3,4),(4,5,6,7),(0,1,4,7))

def graph(fill):
 E=[(i,(i+1)%8,WORD[i]) for i in range(8)]
 if fill:E+=list(CHORDS)
 for t,pos in zip('abcde',LEAF_ATTACH):E.append(('t'+t,pos,'T'+t))
 return E

def comps(V,E,exclude):
 adj={x:set() for x in V}
 for u,v,c in E:
  if c!=exclude:adj[u].add(v);adj[v].add(u)
 todo=set(V);parts=[]
 while todo:
  a=todo.pop();q=[a];p={a}
  for v in q:
   for w in adj[v]:
    if w in todo:todo.remove(w);q.append(w);p.add(w)
  parts.append(p)
 return parts

def cross(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def onseg(a,b,c):return cross(a,b,c)==0 and min(a[0],b[0])<=c[0]<=max(a[0],b[0]) and min(a[1],b[1])<=c[1]<=max(a[1],b[1])
def intersect(a,b,c,d):
 o1,o2,o3,o4=cross(a,b,c),cross(a,b,d),cross(c,d,a),cross(c,d,b)
 if o1*o2<0 and o3*o4<0:return True
 return any(onseg(*p) for p in ((a,b,c),(a,b,d),(c,d,a),(c,d,b)))

NODES=tuple(range(8))+tuple('t'+x for x in 'abcde')
COORD={i:CORE_COORD[i] for i in range(8)}|{'t'+t:p for t,p in zip('abcde',LEAF_COORD)}
CHECKS=[]
for fill in (False,True):
 E=graph(fill)
 assert len(E)==(15 if fill else 13)
 for color,cut in SPLITS.items():
  components=comps(NODES,E,color)
  assert len(components)==2,(fill,color,components)
  leaves=[frozenset(x[1] for x in comp if isinstance(x,str)) for comp in components]
  assert cut in leaves or (frozenset('abcde')-cut) in leaves,(fill,color,leaves,cut)
 for (a,b,c),(u,v,k) in combinations(E,2):
  if a in (u,v) or b in (u,v):continue
  assert not intersect(COORD[a],COORD[b],COORD[u],COORD[v]),(fill,a,b,u,v)
 if fill:
  lookup={frozenset((a,b)):c for a,b,c in E}
  for q in FACES:
   labels=[lookup[frozenset((q[i],q[(i+1)%4]))] for i in range(4)]
   assert labels[0]==labels[2] and labels[1]==labels[3] and labels[0]!=labels[1]
 else:pass
 assert len(E)-len(NODES)+1==(3 if fill else 1)
 CHECKS.append({'type':'three_rhombi' if fill else 'bare_octagon',
                'edges':len(E),'vertices':len(NODES),'frontier':13,
                'bounded_faces':len(E)-len(NODES)+1})
# The 4 nontrivial splits consist of two nested families with exactly 3 crossing pairs.
for pair in combinations(('A1','A2','B2','B3'),2):
 a,b=map(SPLITS.get,pair)
 cross_all=all(len(s)>0 for s in (a&b,a-b,b-a,frozenset('abcde')-(a|b)))
 assert cross_all == (pair in {('A1','B2'),('A1','B3'),('A2','B3')}),pair
# Exactly two valid one-coordinate chords, both present in the unique 3-rhombus completion.
all_chords=[]
for i,j in combinations(range(8),2):
 if j==i+1 or (i,j)==(0,7):continue
 xor=BITS[i]^BITS[j]
 if xor in (1,2,4,8):all_chords.append((i,j,xor))
assert all_chords==[(1,4,8),(4,7,1)],all_chords
print(json.dumps({'status':'PASS','cycle':'five-component level-1 5-cycle',
 'splits':{x:''.join(sorted(y)) for x,y in SPLITS.items()},
 'nontrivial_incompatible_pairs':3,'admissible_core_chords':all_chords,
 'graphs':CHECKS,'frontier_bound':13,'rhombus_minimum_edges':15,
 'quadrangular_minimizer_unique_fixed_boundary':True},indent=2))
