#!/usr/bin/env python3
"""Independent literal-network check of the tree-child DC hardness reduction."""
from itertools import product, combinations
from collections import Counter
import json

def build(n,L):
    adj={}; labs={}
    def node(u,*children):
        assert u not in adj
        adj[u]=list(children)
    def leaf(u):
        node(u); labs[u]=u; return u
    leaf(('o',))
    node(('root',),('o',),('hub',))
    node(('hub',),('stem',0,0),('fork',))
    node(('fork',),('stem',1,0),('stem',2,0))
    for a in range(3):
        for t in range(L):
            node(('stem',a,t),leaf(('stemleaf',a,t)),('stem',a,t+1) if t+1<L else ('core',a,0))
        for j in range(n):
            node(('core',a,j),('port',a,j),('core',a,j+1))
            node(('port',a,j),leaf(('portleaf',a,j)),('r1',j) if a<2 else ('r2',j))
        node(('core',a,n),leaf(('anchor',a)),leaf(('tail',a)))
    for j in range(n):
        node(('r1',j),('split',j))
        node(('split',j),leaf(('side',j)),('r2',j))
        node(('r2',j),leaf(('x',j)))
    return adj,labs

def validate(adj,labs,n,L):
    indeg=Counter(v for cs in adj.values() for v in cs)
    assert indeg[('root',)]==0
    for u,cs in adj.items():
        assert len(cs)==len(set(cs))
        assert all(v in adj for v in cs)
        if u==('root',): assert len(cs)==2
        elif u in labs: assert (indeg[u],len(cs))==(1,0)
        elif u[0] in ('r1','r2'): assert (indeg[u],len(cs))==(2,1)
        else: assert (indeg[u],len(cs))==(1,2)
        if cs: assert any(indeg[v]==1 for v in cs)
    seen=set(); active=set()
    def visit(v):
        assert v not in active
        if v in seen:return
        active.add(v)
        for u in adj[v]:visit(u)
        active.remove(v);seen.add(v)
    visit(('root',));assert seen==set(adj)
    # Independent literal check of the paper's temporal certificate.
    P=L+n+4
    def time(v):
        kind=v[0]
        if v in labs:return P+2
        if kind in ('root','hub','fork'):return ('root','hub','fork').index(kind)
        if kind=='stem':return 3+v[2]
        if kind=='core':return 3+L+v[2]
        if kind=='port':return P+(v[1]==2)
        if kind=='r1':return P
        if kind in ('split','r2'):return P+1
        raise AssertionError(v)
    for u,cs in adj.items():
        for v in cs:
            if v[0] in ('r1','r2'):assert time(u)==time(v)
            else:assert time(u)<time(v)
            assert 2*time(u)+(u[0] in ('r1','r2')) < 2*time(v)+(v[0] in ('r1','r2'))
            assert not (u[0] in ('r1','r2') and v[0] in ('r1','r2'))
    assert {time(v) for v in labs}=={P+2}
    # A shortcut is an arc with another path between its endpoints.
    for u,cs in adj.items():
        for v in cs:
            frontier=[w for w in cs if w!=v];reached=set()
            while frontier:
                w=frontier.pop()
                if w in reached:continue
                reached.add(w);frontier.extend(adj[w])
            assert v not in reached

def display(adj,labs,choices):
    kept={u:[] for u in adj}
    for u,cs in adj.items():
        for v in cs:
            if v[0]=='r1' and u[1]!=choices[v[1]][0]:continue
            if v[0]=='r2':
                j=v[1]; is_c=choices[j][1]
                if (u[0]=='port')!=is_c:continue
            kept[u].append(v)
    def expand(u):
        if u in labs:return u
        cs=kept[u];assert len(cs) in (1,2)
        return expand(cs[0]) if len(cs)==1 else (expand(cs[0]),expand(cs[1]))
    return expand(('root',))

def species_paths(t,labs):
    paths={}
    def rec(s,p):
        if s in labs:
            assert s not in paths
            paths[s]=p;return
        rec(s[0],p+(0,));rec(s[1],p+(1,))
    rec(t,());assert set(paths)==set(labs);return paths

def lcp(a,b):
    i=0
    while i<min(len(a),len(b)) and a[i]==b[i]:i+=1
    return a[:i]

def gene_for(n,edges,labs):
    lab=lambda j:('x',j) if j<n else ('anchor',j-n)
    gs=[((lab(u),lab(v)),('o',)) for u,v in edges]
    # The exact right spine used by the paper/Lean, ending in anchor A coverage.
    seed=('anchor',0)
    L=sum(s[0]=='stemleaf' for s in labs)//3
    coverage=([('anchor',a) for a in range(3)]+[('tail',a) for a in range(3)]
              +[('stemleaf',a,i) for a in range(3) for i in range(L)]
              +[('portleaf',a,j) for a in range(3) for j in range(n)]
              +[('side',j) for j in range(n)]+[('x',j) for j in range(n)])
    assert set(coverage)==set(labs)-{('o',)}
    gs += [(s,('o',)) for s in coverage if s!=seed]
    g=(seed,('o',))
    for h in reversed(gs):g=(h,g)
    return g

def dc(g,paths):
    if g in paths:return paths[g],0,1
    a,ca,na=dc(g[0],paths);b,cb,nb=dc(g[1],paths)
    p=lcp(a,b)
    return p,ca+cb+len(a)+len(b)-2*len(p)-2,na+nb

def baseline(s,n,L):
    kind=s[0]
    b=lambda a:2 if a==0 else 3
    if kind=='o':return 1
    if kind in ('anchor','tail'):return b(s[1])+L+n+1
    if kind=='stemleaf':return b(s[1])+s[2]+1
    if kind=='portleaf':return b(s[1])+L+s[2]+1
    if kind=='side':return L+s[1]+4
    if kind=='x':return L+s[1]+5
    raise AssertionError(s)

def colour(j,n,choices):return j-n if j>=n else 2 if choices[j][1] else choices[j][0]

def evaluate(n,edges,choices,L=None):
    m=len(edges);D=2*m+4*n;H=n+6
    if L is None:L=m*H+D+3
    adj,labs=build(n,L);validate(adj,labs,n,L)
    st=display(adj,labs,choices);paths=species_paths(st,labs)
    for s,p in paths.items():
        inc=0
        if s[0]=='portleaf':
            a,j=s[1:];inc=int(choices[j][0]==a) if a<2 else int(choices[j][1])
        if s[0]=='side':
            a,c=choices[s[1]];inc=int(a==1)+int(not c)
        if s[0]=='x':
            a,c=choices[s[1]];inc=int(a==1 and not c)
        assert len(p)==baseline(s,n,L)+inc
    gene=gene_for(n,edges,labs);root,cost,leaves=dc(gene,paths)
    assert root==()
    lab=lambda j:('x',j) if j<n else ('anchor',j-n)
    C=sum(baseline(lab(u),n,L)+baseline(lab(v),n,L)+1 for u,v in edges)
    C+=sum(baseline(s,n,L)+1 for s in labs if s!=('o',))
    B=C-2*(leaves-1)
    depths=sum(len(paths[lab(u)])+len(paths[lab(v)])+1 for u,v in edges)
    depths+=sum(len(p)+1 for s,p in paths.items() if s!=('o',))
    delta=depths-C
    lcas=sum(len(lcp(paths[lab(u)],paths[lab(v)])) for u,v in edges)
    cuts=sum(colour(u,n,choices)!=colour(v,n,choices) for u,v in edges)
    assert 0<=delta<=D
    assert cost==B+delta-lcas
    assert len(labs)==7+3*L+5*n
    assert len(adj)==13+6*L+14*n
    assert leaves==3*m+12+6*L+10*n
    for u,v in edges:
        h=len(lcp(paths[lab(u)],paths[lab(v)]))
        if colour(u,n,choices)==colour(v,n,choices):assert L<=h<=L+H
        else:assert 0<=h<=2
    for k in range(m+1):
        K=B+D-L*(m-k)
        assert K>=0
        assert (cost<=K)==(cuts<=k)
        if cuts>k:assert cost>=K+3
    return cost,cuts,B,D,L

def verify():
    tested=0;instances=0
    for n in range(3):
        poss=list(combinations(range(n+3),2))
        masks=range(1<<len(poss)) if n<2 else [0,1,3,31,155,(1<<len(poss))-1]
        for mask in masks:
            edges=[e for i,e in enumerate(poss) if mask>>i&1]
            instances+=1
            for choices in product(list(product((0,1),(False,True))),repeat=n):
                evaluate(n,edges,choices);tested+=1
    for n in (1,2,3,4):
        edges=[(j,(j+1)%(n+3)) for j in range(n+3)]+[(0,0),(0,1),(0,1)]
        instances+=1
        for choices in product(list(product((0,1),(False,True))),repeat=n):
            evaluate(n,edges,choices);tested+=1
    print(json.dumps({'instances':instances,'literal_switchings':tested,'status':'passed'}))

if __name__=='__main__':
    import sys
    sys.setrecursionlimit(100000)
    verify()
