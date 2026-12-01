#!/usr/bin/env python3
"""Independent exact finite checks. Standard library only; no Lean compilation."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import prod
from random import Random
import json

@lru_cache(None)
def rooted(taxa):
    if len(taxa)==1: return (taxa[0],)
    first=taxa[0]; rest=taxa[1:]; out=[]
    for k in range(len(rest)):
        for part in combinations(rest,k):
            left=(first,)+part; right=tuple(x for x in rest if x not in part)
            for a in rooted(tuple(sorted(left))):
                for b in rooted(right):out.append((a,b))
    return tuple(out)

def leaves(t):
    if isinstance(t,int):return [t]
    return leaves(t[0])+leaves(t[1])

def canon(a,b):return frozenset((frozenset(a),frozenset(b)))

def graph_splits(t):
    """Build a graph, delete each edge and discover its actual leaf labels."""
    adj={}; label={}; edges=[]
    def visit(x):
        v=len(adj);adj[v]=[]
        if isinstance(x,int):label[v]=x
        else:
            for y in x:
                w=visit(y);adj[v].append(w);adj[w].append(v);edges.append((v,w))
        return v
    visit(t); total=Counter(label.values()); out=set()
    for u,v in edges:
        seen={u};stack=[v]; cnt=Counter()
        while stack:
            a=stack.pop()
            if a in seen:continue
            seen.add(a)
            if a in label:cnt[label[a]]+=1
            stack.extend(adj[a])
        other=total-cnt
        A=set(cnt);B=set(other)
        if len(A)>=2 and len(B)>=2 and A.isdisjoint(B):out.add(canon(A,B))
    return frozenset(out)

def project(splits,R):
    out=set()
    for split in splits:
        a,b=split; aa=a&R;bb=b&R
        if len(aa)>=2 and len(bb)>=2:out.add(canon(aa,bb))
    return frozenset(out)

def prune(t,R):
    if isinstance(t,int):return t if t in R else None
    a=prune(t[0],R);b=prune(t[1],R)
    return b if a is None else a if b is None else (a,b)

def uniq(taxa):
    out={}
    for t in rooted(tuple(taxa)):out.setdefault(graph_splits(t),t)
    return out

def tail_exact(rates,start=0):
    distribution={start:F(1)}
    for p,q in rates:
        d={}
        for j,mass in distribution.items():
            for step,w in ((1,p),(0,1-p-q),(-1,q)):
                d[j+step]=d.get(j+step,F(0))+mass*w
        distribution=d
    return sum(v for j,v in distribution.items() if j<=0)

def main():
    report={}; allR=[]; taxa=frozenset(range(5)); full=uniq(range(5))
    for k in (4,5):
        for R in map(frozenset,combinations(range(5),k)):
            allR.extend((R,s,t) for s,t in uniq(sorted(R)).items())
    restriction_checks=0; influence_checks=0
    for A,t in full.items():
        for R,H,u in allR:
            assert project(A,R)==graph_splits(prune(t,R));restriction_checks+=1
            for B in full:
                gain=len(project(B,R)&H)-len(project(A,R)&H)
                assert gain<=len(B-A)
                if H<=project(A,R):assert gain<=0
                influence_checks+=1
    report['restriction_checks']=restriction_checks;report['influence_checks']=influence_checks
    rng=Random(20261129);profile_checks=0; strict_certificates=0
    for A in full:
        for _ in range(120):
            profile=[(taxa,A,1)]*rng.randrange(4)
            profile +=[(R,H,rng.randrange(1,5)) for R,H,t in rng.sample(allR,rng.randrange(1,8))]
            bad=sum(w for R,H,w in profile if not H<=project(A,R))
            complete=sum(w for R,H,w in profile if R==taxa and H==A)
            cover={s:sum(w for R,H,w in profile if R==taxa and H<=A and s in H) for s in A}
            for B in full:
                d=len(A-B)
                gap=sum(w*(len(project(A,R)&H)-len(project(B,R)&H)) for R,H,w in profile)
                assert gap>=d*(complete-bad)
                assert gap>=sum(cover[s] for s in A-B)-d*bad
                if B!=A and all(v>bad for v in cover.values()):
                    assert gap>0;strict_certificates+=1
                profile_checks+=1
    report.update(profile_checks=profile_checks,strict_certificates=strict_certificates)
    S0=(((0,1),2),3);S1=(((0,2),1),3)
    H0=((((0,1),2),((0,1),2)),3)
    H1=((((0,2),1),((0,2),1)),3)
    assert graph_splits(S0)=={canon((0,1),(2,3))}
    assert graph_splits(S1)=={canon((0,2),(1,3))}
    assert graph_splits(H0)==graph_splits(H1)==frozenset()
    # A duplication at the ABC branch, with copy 1 retaining a,c and copy 2 b.
    # Its displayed observed genealogy is exactly S1.
    assert graph_splits((((0,2),1),3))==graph_splits(S1)
    report['literal_multree_examples']=5
    probability_checks=0; optimal_checks=0
    for den in (3,5,8):
        for i in range(1,den+1):
            for j in range(min(i,den-i+1)):
                p,q=F(i,den),F(j,den)
                if p+q>1 or p<=q:continue
                z=(p+q)/(2*p); c=1-(p-q)**2/(2*(p+q))
                assert 0<z<=1 and 0<=c<1
                assert c==1-p-q+p*z+q/z
                for m in range(10):
                    value=tail_exact([(p,q)]*m)
                    assert value<=c**m
                    if q==0:assert value==(1-p)**m
                    probability_checks+=1
    for den in (4,7,10):
        for i in range(2,den):
            for j in range(1,i):
                u,v=F(i,den),F(j,den);p,q=u*u,v*v
                if p+q>1:continue
                c=1-(u-v)**2
                for m in range(8):
                    assert tail_exact([(p,q)]*m)<=c**m;optimal_checks+=1
    for m in range(1,8):
        rates=[(F(i+2,4*i+9),F(1,4*i+9)) for i in range(m)]
        for z in (F(1,3),F(2,3),F(5,6)):
            assert tail_exact(rates)<=prod(1-p-q+p*z+q/z for p,q in rates)
            probability_checks+=1
    report.update(probability_checks=probability_checks,optimized_tail_checks=optimal_checks)
    for m in range(101):
        mass=prod(1-F(1,(i+2)**2) for i in range(m))
        assert mass==F(m+2,2*(m+1)) and mass>=F(1,2)
    report['telescoping_checks']=101
    report['status']='pass'
    print(json.dumps(report,indent=2))

if __name__=='__main__':main()
