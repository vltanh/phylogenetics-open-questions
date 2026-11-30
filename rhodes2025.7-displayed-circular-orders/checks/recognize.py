#!/usr/bin/env python3
"""Exact displayed-tree circular-order recognition for a binary rooted DAG.

Input JSON: {"vertices": N, "edges": [[u,v], ...], "leaves": {"vertex": "label"}}.
Vertices are 0,...,N-1. No switching enumeration is used. The quartet oracle uses
a four-token DAG search; a signed graph on a single displayed tree controls all
compatible rotations. This is an exact prototype, not a genome-data estimator.
"""
import argparse,json
from collections import deque
from functools import lru_cache
from itertools import combinations

def topology(n,edges):
 children=[[] for _ in range(n)];parents=[[] for _ in range(n)]
 for u,v in edges:
  if not (0<=u<n and 0<=v<n) or u==v:raise ValueError('invalid arc')
  children[u].append(v);parents[v].append(u)
 if len(set(map(tuple,edges)))!=len(edges):raise ValueError('duplicate arc')
 indeg=list(map(len,parents));todo=[v for v in range(n) if not indeg[v]];order=[]
 while todo:
  u=todo.pop();order.append(u)
  for v in children[u]:
   indeg[v]-=1
   if not indeg[v]:todo.append(v)
 if len(order)!=n:raise ValueError('directed cycle')
 return order,children,parents

def validate(n,edges,leaves):
 order,ch,pa=topology(n,edges)
 roots=[v for v in range(n) if not pa[v]]
 if len(roots)!=1:raise ValueError('expected one root')
 root=roots[0]
 if len(leaves)<4 or len(set(leaves.values()))!=len(leaves):raise ValueError('need >=4 distinctly labelled taxa')
 for v in range(n):
  degree=(len(pa[v]),len(ch[v]))
  if v==root:want={(0,2)}
  elif v in leaves:want={(1,0)}
  else:want={(1,2),(2,1)}
  if degree not in want:raise ValueError(f'invalid binary vertex {v}: {degree}')
 return order,ch,pa

def quartet_oracle(order,parents):
 rank={v:i for i,v in enumerate(order)}
 def query(a,b,c,d):
  @lru_cache(None)
  def run(state):
   active=[i for i in range(4) if state[i]>=0 and state[2*(i//2)+1]!=-1]
   if not active:return True
   i=max(active,key=lambda j:rank[state[j]])
   for v in parents[state[i]]:
    own=2*(i//2);other=2-own
    if v in state[other:other+2]:continue
    new=list(state)
    if v==state[own+1-i%2]:new[own]=v;new[own+1]=-1
    else:new[i]=v
    if run(tuple(new)):return True
   return False
  ans=run((a,b,c,d))
  return ans,run.cache_info().currsize
 return query

def one_tree(order,children,parents,leaves):
 """Keep one parent at each hybrid, prune, then suppress unlabelled degree two."""
 keep={(ps[0],v) for v,ps in enumerate(parents) if ps}
 alive=set(leaves)
 for v in reversed(order):
  if v in alive and parents[v]:alive.add(parents[v][0])
 adj={v:set() for v in alive}
 for u,v in keep:
  if u in alive and v in alive:adj[u].add(v);adj[v].add(u)
 while True:
  small=next((v for v in adj if v not in leaves and len(adj[v])<=2),None)
  if small is None:break
  nei=list(adj.pop(small))
  for u in nei:adj[u].remove(small)
  if len(nei)==2:a,b=nei;adj[a].add(b);adj[b].add(a)
 assert all(len(a)==(1 if v in leaves else 3) for v,a in adj.items())
 return adj

def path(adj,a,b):
 seen={a:None};todo=[a]
 for x in todo:
  if x==b:break
  for y in adj[x]:
   if y not in seen:seen[y]=x;todo.append(y)
 out=[];v=b
 while v is not None:out.append(v);v=seen[v]
 return out[::-1]

def circle(adj,leaves,bits=None):
 bits={} if bits is None else bits
 anchor=min(leaves)
 def descend(v,p):
  if v in leaves:return [v]
  cs=sorted(adj[v]-{p})
  if bits.get(v,0):cs.reverse()
  return sum((descend(w,v) for w in cs),[])
 return [anchor]+descend(next(iter(adj[anchor])),anchor)

def pairing(a,b,c,d):return tuple(sorted((tuple(sorted((a,b))),tuple(sorted((c,d))))))

def crossing(order,four):
 s=set(four);a,b,c,d=[x for x in order if x in s]
 return pairing(a,c,b,d)

def base_quartet(adj,four):
 a,b,c,d=four
 ps=[pairing(a,b,c,d),pairing(a,c,b,d),pairing(a,d,b,c)]
 def dist(x,y):return len(path(adj,x,y))-1
 sums=[dist(*q[0])+dist(*q[1]) for q in ps]
 q=ps[sums.index(min(sums))]
 used=set();edges=set()
 for y in (b,c,d):
  pp=path(adj,a,y);used.update(pp);edges.update(frozenset((u,v)) for u,v in zip(pp,pp[1:]))
 branch=[v for v in used if sum(v in e for e in edges)==3]
 assert len(branch)==2
 return q,tuple(sorted(branch))

def solve_signed(vertices,edges):
 """BFS potentials and a contradictory closed walk, if one exists."""
 adj={v:[] for v in vertices}
 for k,(u,v,p,q) in enumerate(edges):adj[u].append((v,p,k));adj[v].append((u,p,k))
 potential={};component={};parents={};roots=[]
 for root in vertices:
  if root in potential:continue
  cid=len(roots);roots.append(root);potential[root]=0;component[root]=cid;parents[root]=None;todo=deque([root])
  while todo:
   u=todo.popleft()
   for v,p,k in adj[u]:
    want=potential[u]^p
    if v not in potential:
     potential[v]=want;component[v]=cid;parents[v]=(u,k);todo.append(v)
    elif potential[v]!=want:
     def chain(x):
      out=[]
      while parents[x] is not None:
       y,e=parents[x];out.append((x,y,e));x=y
      return out
     cu,cv=chain(u),chain(v)
     # Root-to-u, contradictory edge, v-to-root is a signed closed walk.
     walk=[e for _,_,e in cu[::-1]]+[k]+[e for _,_,e in cv]
     assert sum(edges[e][2] for e in walk)%2==1
     return {'feasible':False,'odd_closed_walk':walk}
 return {'feasible':True,'potential':potential,'component':component,'roots':roots}

def recognize(data):
 n=int(data['vertices']);edges=[tuple(e) for e in data['edges']];leaves={int(v):str(s) for v,s in data['leaves'].items()}
 order,ch,pa=validate(n,edges,leaves);tree=one_tree(order,ch,pa,leaves);baseline=circle(tree,leaves)
 query=quartet_oracle(order,pa);constraints=[];states=0;profile={};queries=0
 for four in combinations(sorted(leaves),4):
  a,b,c,d=four;q0,vs=base_quartet(tree,four);cross=crossing(baseline,four);supported=[]
  for q in [pairing(a,b,c,d),pairing(a,c,b,d),pairing(a,d,b,c)]:
   if q==q0:got=True
   else:got,size=query(*q[0],*q[1]);states+=size;queries+=1
   if got:
    supported.append(q)
    if q!=q0:constraints.append((*vs,int(q==cross),q))
  profile[four]=supported
 answer=solve_signed(sorted(v for v in tree if v not in leaves),constraints)
 common={'taxa':len(leaves),'vertices':n,'hybrids':sum(len(x)==2 for x in pa),'quartet_queries':queries,'quartet_states':states,'signed_edges':len(constraints),'base_tree_edges':[list(sorted((v,w))) for v in tree for w in tree[v] if v<w],'baseline_order':[leaves[v] for v in baseline]}
 if not answer['feasible']:
  common.update({'circular':False,'certificate':[{'branch_vertices':constraints[k][:2],'parity':constraints[k][2],'quartet':[[leaves[x] for x in side] for side in constraints[k][3]]} for k in answer['odd_closed_walk']]})
 else:
  c=len(answer['roots']);potential=answer['potential'];component=answer['component'];canonical=circle(tree,leaves,potential)
  common.update({'circular':True,'order':[leaves[v] for v in canonical],'signed_components':c,'distinct_orders_up_to_reversal':2**(c-1),'rotation_vertices':{str(v):{'potential':potential[v],'component':component[v]} for v in potential},'enumeration_rule':'flip all bits in any component; fix component 0 to remove global reversal'})
 return common

if __name__=='__main__':
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('network');args=parser.parse_args()
 print(json.dumps(recognize(json.load(open(args.network))),indent=2))
