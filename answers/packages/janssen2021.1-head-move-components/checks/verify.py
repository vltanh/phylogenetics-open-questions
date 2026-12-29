from functools import lru_cache
from itertools import combinations
from collections import defaultdict, deque, Counter
import json,sys

@lru_cache(None)
def trees(labels):
    if len(labels)==1:return [('l',labels[0])]
    out=[]; x=labels[0]; rest=labels[1:]
    for k in range(len(rest)):
      for part in combinations(rest,k):
       aa=(x,)+part; bb=tuple(z for z in rest if z not in part)
       for a in trees(aa):
        for b in trees(bb):out.append(('t',)+tuple(sorted([a,b])))
    return out

def graph(t):
    E=set(); labels={}; counter=[1]
    def go(t):
      v=counter[0]; counter[0]+=1
      if t[0]=='l':labels[v]=t[1]
      else:
       for c in t[1:]:E.add((v,go(c)))
      return v
    E.add((0,go(t)));return E,labels

def adjacency(E):
    ch=defaultdict(list); pa=defaultdict(list)
    for u,v in E:ch[u].append(v);pa[v].append(u)
    return ch,pa

def valid(E,labels):
    ch,pa=adjacency(E);vs=set(ch)|set(pa)
    if set(labels)!=set(v for v in vs if not ch[v]):return False
    if len(pa[0])!=0 or len(ch[0])!=1:return False
    if any((len(pa[v]),len(ch[v])) not in [(1,0),(1,2),(2,1)] for v in vs if v!=0):return False
    if sum(len(pa[v])==2 for v in vs)!=1:return False
    ind={v:len(pa[v]) for v in vs};q=[0];seen=set()
    while q:
      v=q.pop();seen.add(v)
      for w in ch[v]:
       ind[w]-=1
       if ind[w]==0:q.append(w)
    return seen==vs

def canon(E,labels,details=False):
    ch,pa=adjacency(E);vs=set(ch)|set(pa)
    r=next(v for v in vs if len(pa[v])==2)
    def ancestors(v):
      a={v}; todo=[v]
      while todo:
       for p in pa[todo.pop()]:
        if p not in a:a.add(p);todo.append(p)
      return a
    ar=ancestors(r)
    a,b=pa[r]; common=ancestors(a)&ancestors(b)
    s=max(common,key=lambda v:len(ancestors(v)))
    def treekey(v):
      if v in labels:return ('l',labels[v])
      return ('t',)+tuple(sorted(treekey(w) for w in ch[v]))
    def side(v):
      out=[]
      while v!=r:
       p=next(w for w in ch[v] if w in ar)
       out.append(treekey(next(w for w in ch[v] if w!=p)))
       v=p
      return tuple(out)
    sides=tuple(sorted(side(w) for w in ch[s]))
    h=treekey(ch[r][0]); core=('c',sides,h)
    def ext(v):
      if v==s:return ('h',)
      if v in labels:return ('l',labels[v])
      return ('t',)+tuple(sorted(ext(w) for w in ch[v]))
    ex=ext(ch[0][0])
    def tips(t):
      if t[0]=='l':return (t[1],)
      return tips(t[1])+tips(t[2])
    subset=tuple(sorted(tips(h)+sum((tips(t) for l in sides for t in l),())))
    return (ex,subset,core) if not details else (ex,subset,core,s,r)

def add_arc(E,labels,e,f):
    if e==f:return None
    vs={v for uv in E for v in uv};a=max(vs)+1;b=a+1
    F=E-{e,f}|{(e[0],a),(a,e[1]),(f[0],b),(b,f[1]),(a,b)}
    return F if valid(F,labels) else None

def head_moves(E,labels):
    ch,pa=adjacency(E);r=next(v for v in pa if len(pa[v])==2)
    for u in pa[r]:
      for a,b in E-{(u,r)}:
       w=max(max(x) for x in E)+1
       F=E-{(u,r),(a,b)}|{(a,w),(w,b)}
       und=defaultdict(list)
       for x,y in F:und[x].append(y);und[y].append(x)
       q=deque([(r,0)]);dist={r:0}
       while q:
        x,d=q.popleft()
        if d==2:continue
        for y in und[x]:
         if y not in dist:dist[y]=d+1;q.append((y,d+1))
       if w not in dist:continue
       cc,pp=adjacency(F)
       if len(cc[r])!=1 or len(pp[r])!=1:continue
       p=pp[r][0];c=cc[r][0]
       F=F-{(p,r),(r,c)}
       if (p,c) in F or (u,w) in F or p==c:continue
       F|={(p,c),(u,w)}
       if valid(F,labels):yield F,(u,r,a,b)

def coordinate_neighbors(core):
    _,ss,h=core;l,r=ss
    out=set()
    def emit(l,r,h):out.add(('c',tuple(sorted((l,r))),h))
    for flip in (False,True):
      a,b=(l,r) if not flip else (r,l)
      if h[0]=='t':
       for x,y in [h[1:],h[1:][::-1]]:emit(a+(x,),b,y)
      if a:
       init,last=a[:-1],a[-1]
       emit(init+(h,),b,last)
       if init or b:emit(init,b,('t',)+tuple(sorted((last,h))))
    out.discard(core)
    return out

def test(n):
    reps={}
    for t in trees(tuple(range(n))):
      E,labels=graph(t)
      for e in E:
       for f in E:
        F=add_arc(E,labels,e,f)
        if F:reps[canon(F,labels)]=(F,labels)
    print('n',n,'networks',len(reps),flush=True)
    adj={};checks=0
    for key,(E,labels) in reps.items():
      ex,sub,core=key
      raw=set()
      for F,move in head_moves(E,labels):
       kk=canon(F,labels)
       assert kk[:2]==key[:2],(key,kk,move)
       if kk!=key:raw.add(kk)
      coordinate={(ex,sub,c) for c in coordinate_neighbors(core)}
      assert raw==coordinate,(key,raw-coordinate,coordinate-raw)
      assert raw<=reps.keys()
      adj[key]=raw;checks+=len(raw)
    assert all(x in adj[y] for x in adj for y in adj[x])
    todo=set(reps);components=[]
    while todo:
      start=next(iter(todo));q=[start];seen={start}
      while q:
       for x in adj[q.pop()]:
        if x not in seen:seen.add(x);q.append(x)
      todo-=seen;components.append(seen)
    assert len(components)==len({key[:2] for key in reps})
    for C in components:assert len({k[:2] for k in C})==1
    from math import comb
    def doublefactorial(m):
      z=1
      for i in range(m,0,-2):z*=i
      return z
    expected=sum(comb(n,m)*doublefactorial(2*n-2*m-1) for m in range(2,n+1))
    assert expected==len(components)
    # Compare the iterative classifier with the connected components.
    from classify import signature
    from normalize import normalize
    sig_by_component={}
    maximum_moves=0
    normal_forms={}
    for key,(E,labels) in reps.items():
      data={'edges':list(E),'labels':{str(v):str(x) for v,x in labels.items()}}
      sig=signature(data)
      if key[:2] in sig_by_component:assert sig_by_component[key[:2]]==sig
      sig_by_component[key[:2]]=sig
      out,trace=normalize(key[2]); previous=key[2]
      for op,nxt in trace:
       if op=='mirror':assert previous==nxt
       else:assert nxt in coordinate_neighbors(previous),(op,previous,nxt)
       previous=nxt
      assert out==previous
      assert normal_forms.setdefault(key[1],out)==out
      assert out[2]==('l',key[1][0])
      m=len(key[1]);paid=sum(op!='mirror' for op,_ in trace)
      assert paid<=16*m*m
      maximum_moves=max(maximum_moves,paid)
    assert len(set(sig_by_component.values()))==len(components)
    result=dict(n=n,networks=len(reps),directed_edges=checks,components=len(components),
                size_histogram=dict(sorted(Counter(map(len,components)).items())),
                max_normalization_moves=maximum_moves)
    print(result,flush=True)
    return result

if __name__=='__main__':
    print(json.dumps([test(n) for n in map(int,sys.argv[1:] or [2,3,4])],indent=2))
