#!/usr/bin/env python3
"""Independent exact checks, including Kingman histories, not only table substitution.

The Lean files are not compiled by this script. Sympy is used only for the
separate symbolic inverse identities; the genealogy calculation uses Fraction.
"""
from __future__ import annotations

import collections
from fractions import Fraction as F
from functools import lru_cache
import itertools
import json
import math
from pathlib import Path

import recover as R


def freeze_tree(tree):
    if isinstance(tree,int): return tree
    a,b=map(freeze_tree,tree)
    return tuple(sorted((a,b),key=repr))


def combine(a,b): return tuple(sorted((a,b),key=repr))
def forest_key(f): return tuple(sorted(f,key=repr))


@lru_cache(None)
def merge_step(forest):
    out=collections.defaultdict(F)
    k=len(forest)
    for i,j in itertools.combinations(range(k),2):
        f=[x for h,x in enumerate(forest) if h not in (i,j)]
        f.append(combine(forest[i],forest[j]))
        out[forest_key(f)]+=F(1,k*(k-1)//2)
    return dict(out)


def count_probability(k,j,x):
    """Pure-death spectral formula; rate at r lineages is r(r-1)/2."""
    rates={r:r*(r-1)//2 for r in range(j,k+1)}
    numerator=math.prod(rates[r] for r in range(j+1,k+1))
    return sum((F(numerator,math.prod(rates[r]-rates[l] for r in range(j,k+1) if r!=l))
                * x**rates[l] for l in range(j,k+1)),F(0))


def finite_population(distribution,x):
    out=collections.defaultdict(F)
    for forest,initial in distribution.items():
        k=len(forest)
        steps={forest:F(1)}
        for j in range(k,0,-1):
            probability=count_probability(k,j,x)
            assert probability>=0
            for state,w in steps.items(): out[state]+=initial*probability*w
            if j>1:
                next_steps=collections.defaultdict(F)
                for state,w in steps.items():
                    for nxt,v in merge_step(state).items(): next_steps[nxt]+=w*v
                steps=dict(next_steps)
    return {f:w for f,w in out.items() if w}


def absorb(distribution):
    out=collections.defaultdict(F)
    for forest,initial in distribution.items():
        states={forest:initial}
        for _ in range(len(forest)-1):
            nxt=collections.defaultdict(F)
            for state,w in states.items():
                for target,v in merge_step(state).items(): nxt[target]+=w*v
            states=dict(nxt)
        for state,w in states.items(): out[state[0]]+=w
    return dict(out)


def join_distributions(left,right):
    out=collections.defaultdict(F)
    for a,pa in left.items():
        for b,pb in right.items(): out[forest_key(a+b)]+=pa*pb
    return dict(out)


def add_leaf(distribution,a): return join_distributions(distribution,{(a,):F(1)})


def coalescent_gene_law(shape,x,y,z):
    ab=finite_population({(0,1):F(1)},x)
    if shape=="cat":
        abc=finite_population(add_leaf(ab,2),y)
        abcd=finite_population(add_leaf(abc,3),z)
        return absorb(add_leaf(abcd,4))
    if shape=="bal":
        abc=finite_population(add_leaf(ab,2),y)
        de=finite_population({(3,4):F(1)},z)
        return absorb(join_distributions(abc,de))
    de=finite_population({(3,4):F(1)},y)
    abde=finite_population(join_distributions(ab,de),z)
    return absorb(add_leaf(abde,2))


def clusters(t):
    if isinstance(t,int): return frozenset([t]),set()
    a,ca=clusters(t[0]); b,cb=clusters(t[1]); cl=a|b
    return cl,ca|cb|{cl}


def split_pairs(t,n=5):
    universe=frozenset(range(n))
    _,cc=clusters(t)
    return {tuple(sorted(c if len(c)==2 else universe-c)) for c in cc
            if len(c)==2 or len(c)==n-2}


def split_marginals(law):
    q=[F(0)]*10
    for tree,w in law.items():
        pairs=split_pairs(tree)
        assert len(pairs)==2
        for pair in pairs: q[R.INDEX[pair]]+=w
    return q


def graph(tree,outgroup=None):
    adj=collections.defaultdict(set)
    next_id=[max([outgroup or 0]+list(clusters(tree)[0]))+1]
    def visit(t):
        if isinstance(t,int): return t
        a,b=visit(t[0]),visit(t[1]); v=next_id[0]; next_id[0]+=1
        for x in (a,b): adj[v].add(x); adj[x].add(v)
        return v
    root=visit(tree)
    if outgroup is not None: adj[root].add(outgroup); adj[outgroup].add(root)
    else:
        # Forget the old root and suppress its degree-two vertex.
        a,b=adj[root]
        adj[a].remove(root);adj[b].remove(root)
        adj[a].add(b);adj[b].add(a);del adj[root]
    return adj


def distance_vector(adj,n):
    out=[]
    for a,b in itertools.combinations(range(n),2):
        todo=collections.deque([(a,0)]);seen={a}
        while todo:
            v,d=todo.popleft()
            if v==b: out.append(F(d));break
            for u in adj[v]-seen: seen.add(u);todo.append((u,d+1))
        else: raise AssertionError("disconnected tree")
    return out


def check_quintets():
    ds=[];qs=[]
    for order in R.skeletons():
        a,b,c,d,e=order
        tree=(((a,b),c),(d,e))
        dist=distance_vector(graph(tree),5)
        pairs=split_pairs(tree)
        q=[F(p in pairs) for p in R.PAIRS]
        assert R.to_distance(q)==dist
        assert R.to_splits(dist)==q
        assert sum(dist)==32
        ds.append(dist);qs.append(q)
    mixtures=0
    for i in range(15):
        for j in range(i,15):
            d=[(a+b)/2 for a,b in zip(ds[i],ds[j])]
            q=[(a+b)/2 for a,b in zip(qs[i],qs[j])]
            assert R.to_splits(d)==q
            mixtures+=1
    return {"literal_quintets":15,"two_tree_mixtures":mixtures}


def check_kingman():
    trials=0
    grid=(F(1,4),F(1,2),F(3,4))
    for shape in ("cat","bal","pc"):
        for x,y,z in itertools.product(grid,repeat=3):
            law=coalescent_gene_law(shape,x,y,z)
            assert sum(law.values())==1 and all(p>=0 for p in law.values())
            q=split_marginals(law)
            assert q==R.forward(shape,x,y,z), (shape,x,y,z)
            direct=[sum(w*d for tree,w in law.items()
                        for d in [distance_vector(graph(tree),5)[i]]) for i in range(10)]
            assert direct==R.to_distance(q)
            assert R.to_splits(direct)==q
            trials+=1
    return {"independent_Kingman_models":trials}


def check_symbolic():
    import sympy as s
    x,y,z=s.symbols("X Y Z",positive=True)
    checks=0
    for shape in ("cat","bal","pc"):
        q=R.forward(shape,x,y,z)
        for a,b in zip(R.to_splits(R.to_distance(q)),q): assert s.expand(a-b)==0;checks+=1
    q=R.forward("cat",x,y,z)
    xx=1-q[0]+q[1];v=(5*xx-15*q[1])/2+3*(q[2]-q[3]);t=v-18*(q[2]-q[3]);u=6*q[3]-t/5
    for a,b in ((xx,x),(v,x*y**3),(t,x*y**3*z**6),(u,x*y),(3*(q[7]-q[2])+u,y),(t/v,z**6)):
        assert s.cancel(a-b)==0;checks+=1
    sparse_b=3*xx-9*q[1];sparse_c=6*q[7]+2*sparse_b/3
    for a,b in ((sparse_b,x*y**3*(1+z**6/5)),(sparse_c,x*y**3+(2-x)*y)):
        assert s.cancel(a-b)==0;checks+=1
    q=R.forward("bal",x,y,z)
    xx=1-q[0]+q[1];t=5*(xx-3*q[1])/2;u=6*q[2]-t/5
    for a,b in ((xx,x),(t,x*y**3*z),(u,x*y*z),(t/u,y*y),(u**3/(xx*xx*t),z*z)):
        assert s.cancel(a-b)==0;checks+=1
    q=R.forward("pc",x,y,z)
    a=3*(1-q[0]+q[2]);b=3*(1-q[9]+q[2]);d=(a-b)/2
    for lhs,rhs in ((a,x*y+2*x),(b,x*y+2*y),(d,x-y),
                    (d*d+2*a+2*b+4,(x+y+2)**2),(10-45*q[2]/(x*y),z**6)):
        assert s.cancel(lhs-rhs)==0;checks+=1
    for root in R.ROOTS:
        l,r,k=R.signals(R.model(root,x,y,z))
        cg=x*y**3*(1-z**6)/18;bg=2*x*y*z*(1-y*y)/3
        expected={"a":(-cg,0,None),"b":(cg,0,None),"c":(0,0,0),
                  "d":(0,-cg,None),"e":(0,cg,None),"ab":(0,0,-bg),"de":(0,0,bg)}[root]
        for lhs,rhs in zip((l,r,k),expected):
            if rhs is not None:assert s.expand(lhs-rhs)==0;checks+=1
    return {"symbolic_identities":checks}


def check_decoder():
    trials=0
    for order in R.skeletons():
        # Pull local model values back to the original labels.
        inv=[order.index(i) for i in range(5)]
        for root in R.ROOTS:
            x,y,z=.4,.55,.7
            d=R.relabel(R.to_distance(R.model(root,x,y,z)),inv)
            cs=R.candidates(d)
            exact=[c for c in cs if c["max_distance_residual"]<1e-10]
            assert len(exact)==1,(root,order,exact)
            assert max(abs(a-b) for a,b in zip(exact[0]["exponentials"],(x,y,z)))<1e-10
            trials+=1
    return {"full_labelled_root_decodings":trials}


def check_boundary():
    p=[((((0,1),2),3),4),((((0,4),3),2),1),(((1,3),(2,4)),0)]
    q=[((((0,1),3),2),4),((((0,4),2),3),1),(((1,2),(3,4)),0)]
    pd=[distance_vector(graph(t,outgroup=5),6) for t in p]
    qd=[distance_vector(graph(t,outgroup=5),6) for t in q]
    assert [sum(v) for v in zip(*pd)]==[sum(v) for v in zip(*qd)]
    assert sum((1,3) in split_pairs((t,5),6) for t in p)==1
    assert sum((1,3) in split_pairs((t,5),6) for t in q)==0
    return {"six_taxon_distance_equalities":15,"different_split_probabilities":["1/3","0"]}


def main():
    result={}
    for check in (check_quintets,check_symbolic,check_kingman,check_decoder,check_boundary):
        result.update(check())
    result["Lean_status"]="source-reviewed draft; no compilation or kernel check executed"
    print(json.dumps(result,indent=2))


if __name__=="__main__":main()
