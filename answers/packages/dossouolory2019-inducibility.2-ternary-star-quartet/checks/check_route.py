#!/usr/bin/env python3
"""Independent finite checks of the proposed Q4 centroid proof route."""
from functools import lru_cache
from itertools import product, combinations
from fractions import Fraction as F
from collections import Counter
import json
from pathlib import Path

LEAF=()
STAR=((),(),())
Q4=((),STAR)

@lru_cache(None)
def shapes(n):
    if n==1:return (LEAF,)
    out=set()
    for a in range(1,n):
        b=n-a
        if a>b:continue
        for u,v in product(shapes(a),shapes(b)):
            out.add(tuple(sorted((u,v))))
    for a in range(1,n):
        for b in range(a,n):
            c=n-a-b
            if c<b:continue
            for u,v,w in product(shapes(a),shapes(b),shapes(c)):
                out.add(tuple(sorted((u,v,w))))
    return tuple(sorted(out))

@lru_cache(None)
def moments(t):
    if t==LEAF:return 1,0,0
    vals=[moments(x) for x in t]
    n=sum(x[0] for x in vals)
    star=sum(x[1] for x in vals)
    if len(t)==3:star+=vals[0][0]*vals[1][0]*vals[2][0]
    q=sum(z+(n-x)*y for x,y,z in vals)
    return n,star,q

def restrict(t, kept, offset=0):
    if t==LEAF:return LEAF if offset in kept else None
    ans=[]
    for child in t:
        r=restrict(child,kept,offset)
        offset+=moments(child)[0]
        if r is not None:ans.append(r)
    if not ans:return None
    if len(ans)==1:return ans[0]
    return tuple(sorted(ans))

def unrooted_count(t):
    adj={}
    leaf=set()
    def build(t,parent=None):
        v=len(adj);adj[v]=set()
        if parent is not None:adj[v].add(parent);adj[parent].add(v)
        if not t:leaf.add(v)
        for x in t:build(x,v)
        return v
    root=build(t)
    if len(adj[root])==2:
        a,b=adj.pop(root)
        adj[a].remove(root);adj[b].remove(root)
        adj[a].add(b);adj[b].add(a)
    def component(v,parent):
        if v in leaf:return 1
        return sum(component(w,v) for w in adj[v] if w!=parent)
    score=0
    for v,edges in adj.items():
        if len(edges)==4:
            p=1
            for w in edges:p*=component(w,v)
            score+=p
    return score

def score(branches):
    vals=[moments(x) for x in branches]
    N=sum(x[0] for x in vals)
    ans=sum(q+(N-n)*s for n,s,q in vals)
    if len(vals)==4:
        p=1
        for n,_,_ in vals:p*=n
        ans+=p
    return N,ans

def B(N,x):return F(N*x**3,24)-F(x**4,26)

def centroid(t,counts):
    C=t
    while True:
        N,q=score(C)
        sizes=[moments(x)[0] for x in C]
        largest=max(sizes)
        if 2*largest<=N:return C
        j=sizes.index(largest)
        heavy=C[j]
        assert heavy
        other=C[:j]+C[j+1:]
        up=other[0] if len(other)==1 else tuple(sorted(other))
        C=tuple(sorted((*heavy,up)))
        assert score(C)==(N,q)
        assert max(moments(x)[0] for x in C)<largest
        counts["centroid_moves"]+=1

def main():
    counts=Counter()
    maxima={}
    for n in range(2,10):
        maxq=0
        for t in shapes(n):
            _,s,q=moments(t)
            assert unrooted_count(t)==q
            if n>=4:
                actual=sum(restrict(t,set(S))==Q4 for S in combinations(range(n),4))
                assert actual==q
                counts["direct_four_leaf_restrictions"]+=len(tuple(combinations(range(n),4)))
            actuals=sum(restrict(t,set(S))==STAR for S in combinations(range(n),3))
            assert actuals==s
            counts["direct_three_leaf_restrictions"]+=len(tuple(combinations(range(n),3)))
            C=centroid(t,counts)
            N,Q=score(C)
            assert N==n and Q==q
            xs=[]
            for branch in C:
                m,ss,qq=moments(branch)
                assert F(qq+(N-m)*ss)<=B(N,m)-m*B(N,1)
                xs.append(m)
                counts["balanced_branch_bounds"]+=1
            while len(xs)<4:xs.append(0)
            poly=sum(B(N,x) for x in xs)+xs[0]*xs[1]*xs[2]*xs[3]
            assert poly<=F(59*N**4,9984)
            assert q<=F(59*N**4,9984)-F(N*N,24)+F(N,26)
            counts["trees"]+=1
            maxq=max(maxq,q)
        maxima[n]=maxq
    out={"status":"passed","counts":dict(counts),"finite_maxima":maxima,
         "note":"Finite checks of a proof route, not proof of the quartic or general theorem."}
    Path(__file__).with_name("route_checks.json").write_text(json.dumps(out,indent=2)+"\n")
    print(json.dumps(out,indent=2))
if __name__=="__main__":main()

