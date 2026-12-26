#!/usr/bin/env python3
"""Independent literal NJ replay plus exact rational certificate verification."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json
from generate import pairs, traces, initial, qforms, reduce, allrows, splitvec, pendvec, dot, add

ROOT=Path(__file__).resolve().parents[1]

def literal_matrix(n,graph):
 out=[[F(0) for _ in range(n)] for _ in range(n)]
 for i in range(n):
  todo=[i];ds={i:F(0)}
  for v in todo:
   for u in graph[v]:
    if u not in ds:ds[u]=ds[v]+1;todo.append(u)
  for j in range(n):out[i][j]=ds[j]
 return out

def graph_for(name):
 if name=='five':
  n=5;edges=[(0,5),(1,5),(5,6),(2,6),(6,7),(3,7),(4,7)]
 elif name=='caterpillar':
  n=6;edges=[(0,6),(1,6),(6,7),(2,7),(7,8),(3,8),(8,9),(4,9),(5,9)]
 else:
  n=6;edges=[(0,7),(1,7),(7,6),(2,8),(3,8),(8,6),(4,9),(5,9),(9,6)]
 g={}
 for i,j in edges:g.setdefault(i,set()).add(j);g.setdefault(j,set()).add(i)
 return n,g

def literal_run(matrix,h,require_min=False):
 D=[row[:] for row in matrix];scores=[];labels=[{i} for i in range(len(D))];out=[]
 for i,j in h:
  m=len(D);s=[sum(row) for row in D]
  q={(a,b):(m-2)*D[a][b]-s[a]-s[b] for a,b in pairs(m)}
  scores.extend(q[p]-q[i,j] for p in pairs(m))
  if require_min:assert q[i,j]==min(q.values())
  keep=[a for a in range(m) if a not in (i,j)]
  DD=[[F(0) for _ in range(m-1)] for _ in range(m-1)]
  for a in range(m-2):
   for b in range(m-2):DD[a][b]=D[keep[a]][keep[b]]
   DD[a][-1]=DD[-1][a]=(D[keep[a]][i]+D[keep[a]][j]-D[i][j])/2
  S=labels[i]|labels[j];out.append(S)
  labels=[labels[a] for a in keep]+[S];D=DD
 return scores,out

def tree_graphs(n):
 if n==3:yield {0:{3},1:{3},2:{3},3:{0,1,2}};return
 for g in tree_graphs(n-1):
  h={u+n if u>=n-1 else u:{v+n if v>=n-1 else v for v in ns} for u,ns in g.items()}
  z=max(h)+1
  for a in list(h):
   for b in list(h[a]):
    if a>=b:continue
    hh={u:set(ns) for u,ns in h.items()};hh[a].remove(b);hh[b].remove(a)
    hh[a].add(z);hh[b].add(z);hh[z]={a,b,n-1};hh[n-1]={z};yield hh

WITNESSES={
 'five':(((0,1),(0,1)),[0,F(1,3),0,F(-1,3),F(1,3),0,F(-1,3),F(-2,3),0,F(2,3)]),
 'caterpillar':(((4,5),(3,4),(0,2)),[F(8,11),F(-8,11),0,0,0,0,F(-4,11),F(-2,11),F(-2,11),F(4,11),F(2,11),F(2,11),0,0,0]),
 'balanced':(((2,3),(2,3),(0,2)),[F(8,9),F(-4,9),F(-4,9),0,0,0,0,F(-4,9),F(-4,9),0,F(2,9),F(2,9),F(2,9),F(2,9),0])}

def main():
 book=json.loads((ROOT/'checks/certificates.json').read_text())
 counts={'traces':0,'wrong_traces':0,'literal_rows':0,'witness_runs':0}
 for name,c in book.items():
  n=c['n'];splits=c['splits'];r=F(c['radius_squared']);hs=traces(n,c['fuel'])
  assert len(hs)==len(c['codes'])
  for it,h in enumerate(hs):
   rows,mask=allrows(n,h);good=all(s in splits for s in mask)
   w=[(i,F(v)) for i,v in c['witnesses'][c['codes'][it]]]
   if not good:
    counts['wrong_traces']+=1
    assert w and all(v>=0 and 0<=i<len(rows) for i,v in w)
    a=tuple(-sum((v*rows[i][k] for i,v in w),F(0)) for k in range(len(pairs(n))))
    ee=[dot(a,splitvec(n,s)) for s in splits];gg=sum(ee);nn=dot(a,a)
    assert min(ee)>=0 and gg>0 and nn>0 and r*nn<=gg*gg
    assert all(dot(a,pendvec(n,u))==0 for u in range(n))
   # Literal nonuniform rational distance matrix: this implementation does NOT
   # operate on coefficient vectors or use reduce/qforms from the generator.
   D=[[F(0) for _ in range(n)] for _ in range(n)]
   raw=[]
   for k,(i,j) in enumerate(pairs(n)):
    v=F((k+1)*(k+7)%37+1,k%5+1);D[i][j]=D[j][i]=v;raw.append(v)
   got,_=literal_run(D,h)
   assert got==[dot(a,raw) for a in rows]
   counts['literal_rows']+=len(got);counts['traces']+=1
  print(name,len(hs),'traces checked',flush=True)
 for name,(h,e) in WITNESSES.items():
  c=book[name];n,g=graph_for(name);D=literal_matrix(n,g)
  base=[D[i][j] for i,j in pairs(n)]
  assert base==[2+sum(splitvec(n,s)[k] for s in c['splits']) for k in range(len(base))]
  assert dot(e,e)==F(c['radius_squared'])
  for u in [F(0),F(1,10000),F(1,100)]:
   DD=[row[:] for row in D]
   for k,(i,j) in enumerate(pairs(n)):DD[i][j]=DD[j][i]=D[i][j]+(1+u)*e[k]
   assert min(DD[i][j] for i,j in pairs(n))>0
   margins,clusters=literal_run(DD,h,True)
   U=(1<<n)-1
   masks=[min(sum(1<<i for i in C),U-sum(1<<i for i in C)) for C in clusters]
   assert any(m not in c['splits'] for m in masks)
   counts['witness_runs']+=1
  print(name,'literal graph witness squared norm',dot(e,e),'verified',flush=True)
 shape_counts={}
 for n in (5,6):
  cc={}
  for g in tree_graphs(n):
   internal=[u for u in g if u>=n]
   assert all(len(g[u])==3 for u in internal)
   cherries=sum(sum(v<n for v in g[u])==2 for u in internal)
   cc[cherries]=cc.get(cherries,0)+1
   assert cherries in ({2} if n==5 else {2,3})
  shape_counts[n]=cc
 print('Shape enumeration',shape_counts)
 print('PASS',counts)
 (ROOT/'checks/results.json').write_text(json.dumps({'status':'passed',**counts,'shape_counts':shape_counts},indent=2)+'\n')

if __name__=='__main__':main()
