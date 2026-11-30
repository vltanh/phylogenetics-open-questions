#!/usr/bin/env python3
"""Independent switching/circular-order checks for the exact prototype."""
import json,random
from collections import Counter
from itertools import product,permutations,combinations
from pathlib import Path
import recognize as R

def switching_profiles(n,edges,leaves):
 order,ch,pa=R.topology(n,edges);hybrids=[v for v in range(n) if len(pa[v])==2]
 result={q:set() for q in combinations(sorted(leaves),4)}
 for choices in product((0,1),repeat=len(hybrids)):
  chosen={v:pa[v][c] for v,c in zip(hybrids,choices)}
  descendant=[set() for _ in range(n)]
  for v in leaves:descendant[v]={v}
  for u in order[::-1]:
   for v in ch[u]:
    if v not in chosen or chosen[v]==u:descendant[u]|=descendant[v]
  for q in result:
   for clade in descendant:
    a=frozenset(q)&clade
    if len(a)==2:
     b=frozenset(q)-a
     result[q].add(tuple(sorted((tuple(sorted(a)),tuple(sorted(b))))))
 return result

def all_circles(leaves):
 a=min(leaves);rest=sorted(set(leaves)-{a})
 for p in permutations(rest):
  if p[0]<p[-1]:yield (a,)+p

def canonical(order):
 a=min(order);i=order.index(a);r=tuple(order[i:]+order[:i]);rr=(r[0],)+r[:0:-1]
 return min(r,rr)

def circular(profile,leaves):
 return {o for o in all_circles(leaves) if all(R.crossing(o,q) not in qs for q,qs in profile.items())}

def random_tree(rng,leafn):
 edges=[(0,1),(0,2)];n=3;leaves={1,2}
 while len(leaves)<leafn:
  v=rng.choice(sorted(leaves));leaves.remove(v);leaves.update((n,n+1));edges.extend([(v,n),(v,n+1)]);n+=2
 return n,edges,leaves

def add_hybrid(rng,n,edges):
 for _ in range(10000):
  (u,v),(s,t)=rng.sample(edges,2)
  trial=[e for e in edges if e not in [(u,v),(s,t)]]+[(u,n),(n,v),(s,n+1),(n+1,t),(n,n+1)]
  try:R.topology(n+2,trial)
  except ValueError:continue
  return n+2,trial
 raise RuntimeError('failed to create a DAG')

def butterfly(m,levels):
 assert m>=3 and levels>=1
 edges=[]
 for i in range(m-2):edges.extend([(m+i,i),(m+i,m+i+1)])
 edges.extend([(2*m-2,m-2),(2*m-2,m-1)])
 n=2*m-1;s,t=n,n+1;n+=2
 edges.remove((m,0));edges.remove((2*m-2,m-1));edges.extend([(m,s),(s,0),(2*m-2,t),(t,m-1)])
 left,right=s,t
 for _ in range(levels):
  u,v,h,k=n,n+1,n+2,n+3;n+=4
  edges.extend([(left,u),(right,v),(u,h),(u,k),(v,h),(v,k)])
  left,right=h,k
 z,x=n,n+1;n+=2;edges.extend([(left,z),(right,z),(z,x)])
 leaves={v:'x'+str(v) for v in range(m)};leaves[x]='h'
 return {'vertices':n,'edges':edges,'leaves':leaves}

def connected(vertices,edges):
 vertices=set(vertices)
 if not vertices:return True
 adj={v:set() for v in vertices}
 for u,v in edges:
  if u in vertices and v in vertices:adj[u].add(v);adj[v].add(u)
 seen={min(vertices)};todo=list(seen)
 for u in todo:
  for v in adj[u]:
   if v not in seen:seen.add(v);todo.append(v)
 return seen==vertices

def main():
 rng=random.Random(9041);counts=Counter();classes=Counter()
 for ln in range(4,8):
  for repeat in range(12):
   n,edges,leaves=random_tree(rng,ln)
   for r in range(7):
    if r:n,edges=add_hybrid(rng,n,edges)
    data={'vertices':n,'edges':edges,'leaves':{v:str(v) for v in leaves}}
    pp=switching_profiles(n,edges,leaves);expected=circular(pp,leaves)
    got=R.recognize(data);order,ch,pa=R.validate(n,edges,data['leaves']);oracle=R.quartet_oracle(order,pa)
    for q,qs in pp.items():
     a,b,c,d=q
     for p in [R.pairing(a,b,c,d),R.pairing(a,c,b,d),R.pairing(a,d,b,c)]:
      yes,states=oracle(*p[0],*p[1]);assert yes==(p in qs);counts['oracle_queries']+=1;counts['oracle_states']+=states
    assert oracle.cache_size()<=(n+1)**4
    first=next(iter(pp));a,b,c,d=first
    again,new_states=oracle(a,b,c,d)
    assert new_states==0 and again==(R.pairing(a,b,c,d) in pp[first])
    assert got['circular']==bool(expected)
    if expected:
     assert got['distinct_orders_up_to_reversal']==len(expected)
     bits=got['rotation_vertices'];c=got['signed_components'];tree={int(v):set() for e in got['base_tree_edges'] for v in e}
     for u,v in got['base_tree_edges']:tree[u].add(v);tree[v].add(u)
     found=set()
     for free in product((0,1),repeat=c-1):
      cc=(0,)+free;assignment={int(v):d['potential']^cc[d['component']] for v,d in bits.items()}
      found.add(canonical(R.circle(tree,leaves,assignment)))
     assert found==expected;counts['enumerated_orders']+=len(found)
    else:
     cert=got['certificate'];assert sum(e['parity'] for e in cert)%2==1
     degree=Counter(v for e in cert for v in e['branch_vertices']);assert all(d%2==0 for d in degree.values())
     for e in cert:
      q=tuple(sorted(tuple(sorted(map(int,part))) for part in e['quartet']))
      assert q in pp[tuple(sorted(q[0]+q[1]))]
     counts['odd_certificates']+=1
    classes[(r,got['circular'])]+=1;counts['networks']+=1
    # Every rotation on the literal base tree is checked against every quartet.
    tree=R.one_tree(order,ch,pa,leaves);baseline=R.circle(tree,leaves);ivs=sorted(set(tree)-set(leaves))
    indexed=R.indexed_base_quartets(tree,min(leaves))
    for q in pp:
     assert indexed(q)==R.base_quartet(tree,q)
     counts['indexed_quartets']+=1
    for bb in product((0,1),repeat=len(ivs)):
     b=dict(zip(ivs,bb));circ=R.circle(tree,leaves,b)
     for q in pp:
      q0,(u,v)=R.base_quartet(tree,q);basecross=R.crossing(baseline,q);cross=R.crossing(circ,q)
      a1,b1,c1,d1=q
      for target in [R.pairing(a1,b1,c1,d1),R.pairing(a1,c1,b1,d1),R.pairing(a1,d1,b1,c1)]:
       assert (target!=cross)==(target==q0 or (b[u]^b[v])==int(target==basecross))
       counts['literal_rotation_cases']+=1
 for m in range(3,9):
  for level in range(1,9):
   data=butterfly(m,level);n=data['vertices'];edges=data['edges'];leaves=data['leaves'];r=2*level+1
   assert n==2*m+4*level+3 and len(edges)==n+r-1
   R.validate(n,edges,leaves)
   core=set(range(n))-set(leaves)
   assert connected(core,edges)
   for v in core:assert connected(core-{v},edges)
   got=R.recognize(data);assert got['circular'] and got['distinct_orders_up_to_reversal']==1
   named=got['order'];expected=['x'+str(i) for i in range(m)]+['h']
   def namedcanon(xs):
    i=xs.index('h');o=tuple(xs[i:]+xs[:i]);return min(o,(o[0],)+o[:0:-1])
   assert namedcanon(named)==namedcanon(expected)
   counts['nonouter_butterfly_families']+=1
 # A positive query with a path longer than Python's ordinary recursion limit.
 long=butterfly(3,600);order,ch,pa=R.validate(long['vertices'],long['edges'],long['leaves'])
 oracle=R.quartet_oracle(order,pa);h=max(long['leaves'])
 yes,states=oracle(h,0,1,2);assert yes and states>1000
 assert oracle(h,0,1,2)==(True,0)
 counts['long_path_vertices']=long['vertices'];counts['long_path_oracle_states']=states
 example=butterfly(5,2)
 Path('checks/example.json').write_text(json.dumps(example,indent=2)+'\n')
 Path('checks/example-output.json').write_text(json.dumps(R.recognize(example),indent=2)+'\n')
 result={'checks':dict(counts),'Lean_compilation':'not performed','random_seed':9041,'source':'independent switching enumeration and all circle enumeration'}
 Path('checks/results.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':main()
