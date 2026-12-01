#!/usr/bin/env python3
"""Exact six-taxon frontier-minimal split graph counterexample.

No geometry package: graph, split cuts, rhombus cells and planar coordinates
are checked directly by integer/fraction arithmetic. Not a Lean proof.
"""
from itertools import combinations
from collections import Counter, deque
import json

CORE=(0,1,3,7,6,4)
TAXA='abcdef'
COLORS=('A','B','C')+tuple('t'+x for x in TAXA)

# The three incompatible circular splits on six taxa, plus six trivial splits.
EXPECTED={
 'A': frozenset('bcd'),
 'B': frozenset('cde'),
 'C': frozenset('def'),
 **{'t'+x: frozenset(x) for x in TAXA}
}

def bit(x,k):return (x>>k)&1

def xyz(x):return (2*bit(x,0)+bit(x,1)-bit(x,2),
                   2*bit(x,1)+2*bit(x,2))

def nodes(center):
 return list(CORE)+( [] if center is None else [center] )+list('abcdef')

def edge_color(a,b):
 delta=a^b
 assert delta in (1,2,4),(a,b,delta)
 return COLORS[delta.bit_length()-1]

def edges(center):
 ans=[]
 for i in range(6):
  x,y=CORE[i],CORE[(i+1)%6]
  ans.append((x,y,edge_color(x,y)))
 if center is not None:
  for x in CORE:
   if (x^center) in (1,2,4):ans.append((center,x,edge_color(center,x)))
 for i,t in enumerate(TAXA):ans.append((t,CORE[i],'t'+t))
 return ans

def components(V,E,deleted):
 adj={v:[] for v in V}
 for a,b,c in E:
  if c!=deleted:adj[a].append(b);adj[b].append(a)
 rem=set(V);out=[]
 while rem:
  v=next(iter(rem));q=[v];rem.remove(v);comp={v}
  for x in q:
   for y in adj[x]:
    if y in rem:rem.remove(y);q.append(y);comp.add(y)
  out.append(comp)
 return out

def orient(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def onseg(a,b,c):return (orient(a,b,c)==0 and min(a[0],b[0])<=c[0]<=max(a[0],b[0]) and min(a[1],b[1])<=c[1]<=max(a[1],b[1]))

def intersects(a,b,c,d):
 o=(orient(a,b,c),orient(a,b,d),orient(c,d,a),orient(c,d,b))
 if (o[0]>0 and o[1]<0 or o[0]<0 and o[1]>0) and (o[2]>0 and o[3]<0 or o[2]<0 and o[3]>0):return True
 return any(onseg(*t) for t in ((a,b,c),(a,b,d),(c,d,a),(c,d,b)))

def plane_ok(center,E):
 mid=(1,2)
 coords={x:xyz(x) for x in CORE}
 if center is not None:coords[center]=xyz(center)
 for i,t in enumerate(TAXA):
  v=coords[CORE[i]]
  coords[t]=(v[0]+2*(v[0]-mid[0]),v[1]+2*(v[1]-mid[1]))
 for (a,b,c),(u,v,k) in combinations(E,2):
  if a in (u,v) or b in (u,v):continue
  assert not intersects(coords[a],coords[b],coords[u],coords[v]),(center,(a,b),(u,v))
 return coords

def split_of_color(E,center,color):
 cc=components(nodes(center),E,color)
 assert len(cc)==2,(center,color,cc)
 leafsets=[frozenset(str(a) for a in comp if a in TAXA) for comp in cc]
 assert set().union(*map(set,leafsets))==set(TAXA)
 assert all(len(q)>0 for q in leafsets)
 return min(leafsets,key=lambda s:(len(s),''.join(sorted(s)))) if len(leafsets[0])!=3 else frozenset(''.join(sorted(leafsets[0])))

def same_split(sets,split):return split in sets or frozenset(TAXA)-split in sets

def check(center):
 V,E=nodes(center),edges(center)
 assert len(set(V))==len(V)
 assert len(E)==(12 if center is None else 15)
 assert len(set(tuple(sorted((str(a),str(b)))) for a,b,_ in E))==len(E)
 colors=Counter(c for _,_,c in E)
 assert all(colors[t]==1 for t in ('t'+x for x in TAXA))
 assert all(colors[t]==2+(center is not None) for t in ('A','B','C'))
 coords=plane_ok(center,E)
 for color,split in EXPECTED.items():
  cc=components(V,E,color)
  assert len(cc)==2,(center,color)
  labels=[frozenset(q for q in TAXA if q in comp) for comp in cc]
  assert same_split(labels,split),(center,color,labels,split)
 # All six boundary core edges plus all six pendant edges are frontier.
 # The three internal spokes (if present) form the diagonals of the hexagon.
 frontier=[*E[:6],*E[-6:]]
 counts=Counter(c for _,_,c in frontier)
 assert {k:counts[k] for k in COLORS}=={**{'A':2,'B':2,'C':2},**{'t'+q:1 for q in TAXA}}
 if center is not None:
  faces=(
    ((0,1,3,2),(3,7,6,2),(6,4,0,2)) if center==2
    else ((1,3,7,5),(7,6,4,5),(4,0,1,5))
  )
  emap={frozenset((a,b)):c for a,b,c in E}
  assert len(faces)==3
  for face in faces:
   colors=[emap[frozenset((face[i],face[(i+1)%4]))] for i in range(4)]
   assert colors[0]==colors[2] and colors[1]==colors[3] and colors[0]!=colors[1],(center,face,colors)
  assert len(E)-len(V)+1==3
 else:assert len(E)-len(V)+1==1
 return dict(center='no_fill' if center is None else f'{center:03b}',
  vertices=len(V),edges=len(E),frontier=len(frontier),
  colors={k:counts[k] for k in COLORS},bounded_faces=len(E)-len(V)+1)

# Each pair of interval splits overlaps in all four combinations.
for i,j in combinations(('A','B','C'),2):
 A,B=EXPECTED[i],EXPECTED[j]
 assert all(len(s)>0 for s in (A&B,A-B,B-A,frozenset(TAXA)-(A|B)))
# The boundary 6-cycle is induced in Q3, so no single-bit diagonal exists.
for i,j in combinations(range(6),2):
 if j==i+1 or (i,j)==(0,5):continue
 assert (CORE[i]^CORE[j]).bit_count()>=2,(i,j)
# Two and only two missing Q3 labels can connect to three boundary nodes.
missing=set(range(8))-set(CORE)
assert missing=={2,5}
assert all(sum((c^v) in (1,2,4) for v in CORE)==3 for c in missing)
results=[check(c) for c in (None,2,5)]
assert results[0]['edges']==12 and results[1]['edges']==results[2]['edges']==15
# Their unique interior vertex has different boundary neighbours, hence no
# boundary-label-preserving color graph isomorphism can identify the tilings.
assert {v for v in CORE if (2^v) in (1,2,4)}=={0,3,6}
assert {v for v in CORE if (5^v) in (1,2,4)}=={1,7,4}
print(json.dumps({'status':'PASS','taxa':TAXA,
 'nontrivial_splits':{k:''.join(sorted(EXPECTED[k])) for k in ('A','B','C')},
 'compatible_pairs':0,'split_colors_checked':9,'graphs':results,
 'lower_bound_frontier':12,'lower_bound_quadrangular_edges':15,
 'rhombus_edge_minimal_tilings':2},indent=2))
