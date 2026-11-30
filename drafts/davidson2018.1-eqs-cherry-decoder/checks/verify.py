#!/usr/bin/env python3
"""Independent literal-graph checks; finite evidence, not a replacement for proofs."""
from __future__ import annotations
from itertools import combinations
from collections import deque
from pathlib import Path
import sys,random,json
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from decoder import decode, TreeQueries

def all_trees(n):
    ts=[{0:{-1},1:{-1},2:{-1},-1:{0,1,2}}]
    for x in range(3,n):
        new=[]
        for t in ts:
            for a,b in [(a,b) for a in t for b in t[a] if a<b]:
                u=-(x-1);s={k:set(v) for k,v in t.items()}
                s[a].remove(b);s[b].remove(a);s[a].add(u);s[b].add(u)
                s[u]={a,b,x};s[x]={u};new.append(s)
        ts=new
    return ts

def random_tree(n,rng):
    t={0:{-1},1:{-1},2:{-1},-1:{0,1,2}}
    for x in range(3,n):
        a,b=rng.choice([(a,b) for a in t for b in t[a] if a<b]);u=-(x-1)
        t[a].remove(b);t[b].remove(a);t[a].add(u);t[b].add(u)
        t[u]={a,b,x};t[x]={u}
    return t

def path(t,a,b):
    stack=[a];parent={a:None}
    for v in stack:
        if v==b:break
        for u in t[v]:
            if u!=parent[v]:parent[u]=v;stack.append(u)
    out=[];v=b
    while v is not None:out.append(v);v=parent[v]
    return out[::-1]

def branches(t,v,w):
    toward=path(t,v,w)[1];ans=[]
    for u in t[v]:
        if u==toward:continue
        stack=[(u,v)];leaves=[]
        while stack:
            a,b=stack.pop()
            if a>=0:leaves.append(a)
            else:stack.extend((c,a) for c in t[a] if c!=b)
        ans.append(leaves)
    assert len(ans)==2
    return ans

def path_system(t,rng):
    q=[]
    for v,w in combinations((x for x in t if x<0),2):
        groups=branches(t,v,w)+branches(t,w,v)
        q.append(tuple(rng.choice(g) for g in groups))
    return q

def median(t,a,b,c):
    z=set(path(t,a,b))&set(path(t,a,c))&set(path(t,b,c))
    assert len(z)==1
    return next(iter(z))

def displayed(t,q):
    a,b,c,d=q
    return set(path(t,a,b)).isdisjoint(path(t,c,d))

def endpoints(t,q):
    a,b,c,d=q
    return frozenset((median(t,a,b,c),median(t,c,d,a)))

def invariant(t,qs):
    leaves=[x for x in t if x>=0];internals={x for x in t if x<0}
    assert all(displayed(t,q) for q in qs)
    assert {endpoints(t,q) for q in qs}=={frozenset(p) for p in combinations(internals,2)}
    separated={frozenset((a,b)) for q in qs for a in q[:2] for b in q[2:]}
    cherries=[]
    for x,y in combinations(leaves,2):
        is_cherry=t[x]==t[y]
        assert (frozenset((x,y)) not in separated)==is_cherry
        if is_cherry:cherries.append((x,y))
    return cherries

def quotient(t,qs,x,y):
    v=next(iter(t[x]));assert t[y]=={v}
    w=next(z for z in t[v] if z not in (x,y))
    s={a:set(b) for a,b in t.items() if a not in (y,v)}
    s[x]={w};s[w].remove(v);s[w].add(x)
    out=[]
    for q in qs:
        z=tuple(x if a==y else a for a in q)
        if len(set(z))==4:out.append(z)
    return s,out

def same_tree(t,decoded,n):
    query=TreeQueries(decoded.components,n)
    # All three resolutions of all four-sets are checked against literal graph paths.
    for a,b,c,d in combinations(range(n),4):
        for q in ((a,b,c,d),(a,c,b,d),(a,d,b,c)):
            assert query.displays(q)==displayed(t,q)


def run():
    rng=random.Random(20261129);systems=decodings=quotients=quartet_checks=0
    for n in range(4,8):
        for t in all_trees(n):
            for trial in range(3):
                qs=path_system(t,rng)
                if trial==1:qs=qs+qs[:3]
                if trial==2:
                    for ss in combinations(range(n),4):
                        a,b,c,d=ss
                        q=next(q for q in ((a,b,c,d),(a,c,b,d),(a,d,b,c)) if displayed(t,q))
                        if rng.randrange(3)==0:qs.append(q)
                systems+=1
                for reverse in (False,True):
                    ans=decode(n,qs,reverse_queue=reverse)
                    assert ans.certified, (n,qs,ans)
                    assert ans.record_moves<=4*len(qs)*(n.bit_length()-1)
                    same_tree(t,ans,n)
                    decodings+=1;quartet_checks+=3*len(list(combinations(range(n),4)))
                s={a:set(b) for a,b in t.items()};q=qs[:]
                while len([a for a in s if a>=0])>3:
                    cs=invariant(s,q)
                    x,y=rng.choice(cs)
                    s,q=quotient(s,q,x,y);quotients+=1
                invariant(s,q)
    for n in [8,9,12,16,24,40,64,100]:
        t=random_tree(n,rng);qs=path_system(t,rng)
        for reverse in (False,True):
            ans=decode(n,qs,reverse_queue=reverse);assert ans.certified
            assert ans.record_moves<=4*len(qs)*(n.bit_length()-1)
            # Compare every original path record and random full quartets.
            query=TreeQueries(ans.components,n)
            assert all(query.displays(q) for q in qs)
            for _ in range(300):
                a,b,c,d=rng.sample(range(n),4)
                assert query.displays((a,b,c,d))==displayed(t,(a,b,c,d))
            decodings+=1
        systems+=1
    # A sparse definitive five-leaf input has a false zero-good pair {1,4}.
    sparse=[(0,1,2,3),(0,2,3,4)]
    compat=[t for t in all_trees(5) if all(displayed(t,q) for q in sparse)]
    assert len(compat)==1 and compat[0][1]!=compat[0][4]
    assert not any(1 in q[:2] and 4 in q[2:] or 4 in q[:2] and 1 in q[2:] for q in sparse)
    _,sq=quotient({**compat[0]},sparse,0,1) # a genuine cherry remains valid
    assert len(sq)==1
    bad=decode(4,[(0,1,2,3),(0,2,1,3),(0,3,1,2)])
    assert not bad.certified
    # Invalid records and a three-leaf base case.
    assert decode(3,[]).certified
    for q in [(0,0,1,2),(0,1,2,4)]:
        try: decode(4,[q])
        except ValueError:pass
        else:raise AssertionError('invalid record accepted')
    report={'systems':systems,'decodings':decodings,'quotient_invariant_steps':quotients,
            'exhaustive_resolution_checks':quartet_checks,'max_taxa':100,
            'sparse_definitive_counterexample':True,'fallback_and_input_validation':True}
    print(json.dumps(report,indent=2))
    return report

if __name__=='__main__':run()
