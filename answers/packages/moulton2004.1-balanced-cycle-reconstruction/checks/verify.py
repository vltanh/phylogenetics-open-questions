#!/usr/bin/env python3
"""Exact, independent tests of the balanced-cycle reconstruction theorem.
No external packages. All probabilistic weights are rational.
"""
from fractions import Fraction as F
from itertools import permutations, product
from functools import lru_cache
from random import Random
import json
from pathlib import Path

@lru_cache(None)
def shapes(labels):
    if len(labels)==1: return (labels[0],)
    out=[]
    # Ordered shapes with leaf order fixed. Distinct orders are tested separately.
    for k in range(1,len(labels)):
        for a in shapes(labels[:k]):
            for b in shapes(labels[k:]): out.append((a,b))
    return tuple(out)

def leaves(t):
    return [t] if isinstance(t,int) else leaves(t[0])+leaves(t[1])

def cuts(t):
    if isinstance(t,int): return [frozenset([t])]
    return [frozenset(leaves(t))]+cuts(t[0])+cuts(t[1])

def plus(a,b,moduli): return tuple((x+y)%m for x,y,m in zip(a,b,moduli))
def total(v,moduli):
    z=(0,)*len(moduli)
    for x in v: z=plus(z,x,moduli)
    return z

def cycles(p):
    unseen=set(range(len(p))); out=[]
    while unseen:
        x=min(unseen); b=[]
        while x in unseen:
            unseen.remove(x); b.append(x); x=p[x]
        out.append(b)
    return out

def balanced(p,g,moduli):
    z=(0,)*len(moduli)
    return all(total((g[i] for i in b),moduli)==z for b in cycles(p))

def reconstruct(t,g,moduli):
    """Literal recursive routing: close each zero-charge residue."""
    z=(0,)*len(moduli)
    if isinstance(t,int):
        return ([[t]],[]) if g[t]==z else ([],[t])
    ca,oa=reconstruct(t[0],g,moduli); cb,ob=reconstruct(t[1],g,moduli)
    o=oa+ob; c=ca+cb
    if total((g[i] for i in o),moduli)==z: return c+[o],[]
    return c,o

def cover_perm(n,cover):
    p=list(range(n))
    for b in cover:
        for i,j in zip(b,b[1:]+b[:1]): p[i]=j
    return tuple(p)

def crossing(A,p): return sum((i in A)!=(p[i] in A) for i in range(len(p)))
def mul(xs):
    z=F(1)
    for x in xs: z*=x
    return z

def q_and_pairs(t,g,moduli,w):
    n=len(g); cs=cuts(t); z=(0,)*len(moduli)
    active=[total((g[i] for i in A),moduli)!=z for A in cs]
    q=mul(r for r,a in zip(w,active) if a)
    p=[[mul(r for r,A in zip(w,cs) if (i in A)!=(j in A)) for j in range(n)] for i in range(n)]
    return q,p,active

def score(p,perm): return mul(p[i][j] for i,j in enumerate(perm))

def cycle_dp(p,g,moduli):
    """Held--Karp cycles, then anchored balanced-block subset DP; returns q^2."""
    n=len(g); z=(0,)*len(moduli); end=1<<n
    best_cycle={0:F(1)}
    D={}
    for mask in range(1,end):
        a=(mask&-mask).bit_length()-1
        if mask==(1<<a):
            D[mask,a]=F(1)
        else:
            for j in range(n):
                if j==a or not(mask>>j&1): continue
                prev=mask^(1<<j)
                D[mask,j]=max((D.get((prev,k),F(0))*p[k][j]
                              for k in range(n) if prev>>k&1),default=F(0))
        best_cycle[mask]=max(D.get((mask,j),F(0))*p[j][a] for j in range(n))
    charges={0:z}
    for mask in range(1,end):
        low=mask&-mask
        charges[mask]=plus(charges[mask^low],g[low.bit_length()-1],moduli)
    dp={0:F(1)}
    for mask in range(1,end):
        a=mask&-mask; sub=mask; best=F(0)
        while sub:
            if sub&a and charges[sub]==z:
                best=max(best,best_cycle[sub]*dp[mask^sub])
            sub=(sub-1)&mask
        dp[mask]=best
    return dp[end-1]

def run():
    rng=Random(716283); counts=dict(flow_cases=0,permutation_comparisons=0,boundary_cases=0,dp_cases=0,stability_cases=0)
    for moduli in [(2,),(3,),(2,2),(4,)]:
        alphabet=list(product(*(range(m) for m in moduli)))
        z=(0,)*len(moduli)
        for n in range(1,7):
            ts=list(shapes(tuple(range(n))))
            gs=[]
            if n<=4:
                for prefix in product(alphabet,repeat=n-1):
                    s=total(prefix,moduli)
                    gs.append(prefix+(tuple((-x)%m for x,m in zip(s,moduli)),))
            else:
                for _ in range(12):
                    pre=tuple(rng.choice(alphabet) for _ in range(n-1)); s=total(pre,moduli)
                    gs.append(pre+(tuple((-x)%m for x,m in zip(s,moduli)),))
            for t in ts if n<=4 else rng.sample(ts,min(4,len(ts))):
                cs=cuts(t)
                for g in gs:
                    cover,opened=reconstruct(t,g,moduli)
                    assert not opened
                    assert sorted(i for b in cover for i in b)==list(range(n))
                    sigma=cover_perm(n,cover)
                    assert balanced(sigma,g,moduli)
                    active=[total((g[i] for i in A),moduli)!=z for A in cs]
                    assert all(crossing(A,sigma)==2*on for A,on in zip(cs,active))
                    counts['flow_cases']+=1
                    w=[rng.choice([F(0),F(1,3),F(2,3),F(1)]) for _ in cs]
                    q,p,_=q_and_pairs(t,g,moduli,w)
                    assert score(p,sigma)==q*q
                    counts['boundary_cases']+=1
                    for perm in permutations(range(n)):
                        if balanced(perm,g,moduli):
                            counts['permutation_comparisons']+=1
                            assert all(crossing(A,perm)>=2 for A,on in zip(cs,active) if on)
                            assert score(p,perm)<=q*q
                    if n<=5 and counts['flow_cases']%7==0:
                        assert cycle_dp(p,g,moduli)==q*q
                        counts['dp_cases']+=1
                    if n>=2:
                        t2=rng.choice(ts); w2=[rng.choice([F(0),F(1,4),F(3,4),F(1)]) for _ in cuts(t2)]
                        q2,p2,_=q_and_pairs(t2,g,moduli,w2)
                        delta=max(abs(p[i][j]-p2[i][j]) for i in range(n) for j in range(n))
                        assert abs(q-q2)<=F(n,2)*delta
                        counts['stability_cases']+=1
    # A genuine JC example: balanced pair matchings are strictly insufficient.
    t=((0,1),(2,3)); g=((1,0),(0,1),(1,0),(0,1)); moduli=(2,2)
    cs=cuts(t); w=[F(1,2) if len(A)==2 else F(1) for A in cs]
    q,p,_=q_and_pairs(t,g,moduli,w)
    b=tuple([2,3,0,1])
    assert balanced(b,g,moduli) and score(p,b)<q*q
    counts['jc_pairing_gap']={'q_squared':str(q*q),'matching_score':str(score(p,b))}
    out=Path(__file__).with_name('results.json'); out.write_text(json.dumps(counts,indent=2)+'\n')
    print(json.dumps(counts,indent=2))

if __name__=='__main__': run()
