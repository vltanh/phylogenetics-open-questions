#!/usr/bin/env python3
"""Literal-graph and displayed-species-tree checks, independent of project code."""
from fractions import Fraction as F
from itertools import product
import json
from collections import deque


class Graph:
    def __init__(self):self.adj={};self.nodes={}
    def add_edge(self,u,v,w):
        self.adj.setdefault(u,{})[v]={'w':w};self.adj.setdefault(v,{})
        self.nodes.setdefault(u,{});self.nodes.setdefault(v,{})
    def __iter__(self):return iter(self.adj)
    def __len__(self):return len(self.adj)
    def __getitem__(self,v):return self.adj[v]
    @property
    def edges(self):return [(u,v) for u in self.adj for v in self.adj[u]]
    def successors(self,v):return iter(self.adj[v])
    def predecessors(self,v):return [u for u in self.adj if v in self.adj[u]]
    def in_degree(self,v):return len(self.predecessors(v))
    def out_degree(self,v):return len(self.adj[v])
    def remove_edge(self,u,v):del self.adj[u][v]
    def copy(self):
        g=Graph()
        for u,v in self.edges:g.add_edge(u,v,self.adj[u][v]['w'])
        g.nodes={k:dict(v) for k,v in self.nodes.items()}
        return g


def undirected(g):
    adj={v:{} for v in g}
    for u,v in g.edges:adj[u][v]=adj[v][u]=g[u][v]['w']
    return adj


def connected(adj,vertices):
    if not vertices:return True
    seen=set();stack=[next(iter(vertices))]
    while stack:
        v=stack.pop()
        if v in seen:continue
        seen.add(v)
        stack.extend(w for w in adj[v] if w in vertices and w not in seen)
    return seen==vertices


def is_dag(g):
    indegree={v:g.in_degree(v) for v in g}
    queue=deque(v for v in g if indegree[v]==0);count=0
    while queue:
        v=queue.popleft();count+=1
        for w in g.successors(v):
            indegree[w]-=1
            if indegree[w]==0:queue.append(w)
    return count==len(g)


def make_graph(r, swap=False):
    g=Graph()
    a,b=('b','a') if swap else ('a','b')
    edges=[('R0','U',1),('R0','C',1),('U','A',1),('U',b,2),
           ('A',a,1),('A','H0',1),('C','c',1),('C','H0',1)]
    for i in range(1,r):
        edges += [(f'R{i}',f'R{i-1}',1),(f'R{i}',f'S{i}',1),
                  (f'S{i}',f'z{i}',1),(f'S{i}',f'H{i}',1),
                  (f'H{i-1}',f'H{i}',1)]
    edges += [(f'H{r-1}','x',1)]
    for u,v,w in edges:g.add_edge(u,v,w=w)
    for v in g:
        g.nodes[v]['label']=v if g.out_degree(v)==0 else ''
        g.nodes[v]['kind']=('leaf' if g.out_degree(v)==0 else
                           'hybrid' if g.in_degree(v)==2 else
                           'root' if g.in_degree(v)==0 else 'tree')
    return g


def choose(g,r,bits):
    t=g.copy()
    for i,b in enumerate(bits):
        keep=('A' if b else 'C') if i==0 else (f'H{i-1}' if b else f'S{i}')
        for u in list(t.predecessors(f'H{i}')):
            if u!=keep:t.remove_edge(u,f'H{i}')
    return t


def canon(t,root,leaves):
    def rec(v):
        if v in leaves:return (0,('leaf',v))
        children=[]
        for w in t.successors(v):
            out=rec(w)
            if out is not None:
                length,shape=out
                children.append((length+t[v][w]['w'],shape))
        if not children:return None
        if len(children)==1:return children[0]
        return (0,('node',tuple(sorted(children,key=repr))))
    result=rec(root)
    return result[1] if result else None


def quartet_law(t,u):
    g=undirected(t)
    taxa=['a','b','c','x']
    def dist(a,b):
        queue=deque([(a,None,0)])
        while queue:
            v,parent,d=queue.popleft()
            if v==b:return d
            queue.extend((w,v,d+length) for w,length in g[v].items() if w!=parent)
        raise AssertionError('Disconnected displayed tree')
    sums=[dist('a','x')+dist('b','c'),dist('b','x')+dist('a','c'),
          dist('a','b')+dist('c','x')]
    lo=min(sums);hi=max(sums)
    assert sums.count(lo)==1 and sums.count(hi)==2
    assert (hi-lo)%2==0
    length=(hi-lo)//2
    minor=u**length/F(3)
    law=[minor,minor,minor]
    law[sums.index(lo)]=1-2*minor
    return law


def main():
    canonical_checks,quartet_checks=0,0
    for r in range(1,9):
        g0,g1=make_graph(r),make_graph(r,True)
        for g in [g0,g1]:
            assert is_dag(g)
            assert len(g)==4*r+5 and len(g.edges)==5*r+4
            assert sum(g.in_degree(v)==2 for v in g)==r
            assert sum(g.out_degree(v)==0 for v in g)==r+3
            for v in g:
                degrees=(g.in_degree(v),g.out_degree(v))
                assert degrees in [(0,2),(1,2),(2,1),(1,0)]
            adj=undirected(g)
            core={v for v in g if g.out_degree(v)>0}
            assert connected(adj,core)
            assert all(connected(adj,core-{v}) for v in core)
            core_edges=sum(u in core and v in core for u,v in g.edges)
            assert core_edges-len(core)+1==r
        # A label-preserving rooted isomorphism must preserve this local invariant.
        def leaf_parent_has_hybrid_child(g,label):
            parent,=g.predecessors(label)
            return any(g.in_degree(v)==2 for v in g.successors(parent))
        assert leaf_parent_has_hybrid_child(g0,'a')
        assert not leaf_parent_has_hybrid_child(g1,'a')
        roots=f'R{r-1}'
        leaves={v for v in g0 if g0.out_degree(v)==0}
        laws={u:[[F(0)]*3,[F(0)]*3] for u in [F(1,2),F(2,3),F(3,4)]}
        mismatch=0
        for bits in product([False,True],repeat=r):
            t0,t1=choose(g0,r,bits),choose(g1,r,bits)
            differ=canon(t0,roots,leaves)!=canon(t1,roots,leaves)
            assert differ==all(bits)
            mismatch+=differ
            canonical_checks+=1
            for u, pair in laws.items():
                for t,acc in zip([t0,t1],pair):
                    law=quartet_law(t,u)
                    for j in range(3):acc[j]+=law[j]/(2**r)
        assert mismatch==1
        eps=F(1,2**r)
        for u,(p,q) in laws.items():
            a=((1-eps)*u+eps*u*u)/3
            delta=eps*(1-u)
            assert p==[a+delta,a,1-2*a-delta]
            assert q==[a,a+delta,1-2*a-delta]
            assert all(x>0 for x in p+q)
            assert sum(p)==sum(q)==1
            quartet_checks+=1
    print(json.dumps({'graph_pairs':8,'one_level_r_blob_checks':16,
                      'full_displayed_metric_tree_comparisons':canonical_checks,
                      'exact_averaged_quartet_laws':quartet_checks,
                      'novelty_or_Lean_verification':'not assessed by this script'},indent=2))


if __name__=='__main__':main()
