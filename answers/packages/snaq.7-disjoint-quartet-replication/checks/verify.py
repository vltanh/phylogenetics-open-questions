#!/usr/bin/env python3
"""Exact independent checks. Python standard library only; no proof-kernel claim."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb
import json

def absorption(k, l, z):
    """Kingman P(k -> l after t), with z=exp(-t), by distinct eigenvalues."""
    if l > k:return F(0)
    rates={j:F(comb(j,2)) for j in range(l,k+1)}
    numerator=F(1)
    for j in range(l+1,k+1):numerator*=rates[j]
    out=F(0)
    for j in range(l,k+1):
        den=F(1)
        for h in range(l,k+1):
            if h!=j:den*=rates[h]-rates[j]
        out+=z**int(rates[j])/den
    return numerator*out

Q=(sum(1<<(2*i) for i in range(4)), sum(1<<(2*i+1) for i in range(4)))

def detect(mask, q):
    labels=[i for i in range(4) if mask&(1<<(2*i+q))]
    if len(labels)!=2:return 0
    pair=frozenset(labels)
    if pair in (frozenset((0,1)),frozenset((2,3))):return 1
    if pair in (frozenset((0,2)),frozenset((1,3))):return 2
    return 3

def merge(state, i, j):
    blocks,a,b=state
    block=blocks[i]|blocks[j]
    new=tuple(sorted([x for h,x in enumerate(blocks) if h not in (i,j)]+[block]))
    return (new,a or detect(block,0),b or detect(block,1))

@lru_cache(None)
def after_mergers(state, steps):
    if not steps:return {state:F(1)}
    out=defaultdict(F);k=len(state[0]);den=comb(k,2)
    for i,j in combinations(range(k),2):
        for s,p in after_mergers(merge(state,i,j),steps-1).items():out[s]+=p/den
    return dict(out)

def finite_population(state,z):
    k=len(state[0]);out=defaultdict(F)
    for l in range(1,k+1):
        mass=absorption(k,l,z)
        for s,p in after_mergers(state,k-l).items():out[s]+=mass*p
    assert sum(out.values())==1
    assert all(p>=0 for p in out.values())
    return dict(out)

def combine(left,right):
    assert not(left[1] and right[1] and left[1]!=right[1])
    assert not(left[2] and right[2] and left[2]!=right[2])
    return (tuple(sorted(left[0]+right[0])),left[1] or right[1],left[2] or right[2])

@lru_cache(None)
def root_joint(state):
    blocks,a,b=state
    if a and b:return {(a,b):F(1)}
    out=defaultdict(F);den=comb(len(blocks),2)
    assert den
    for i,j in combinations(range(len(blocks)),2):
        for pair,p in root_joint(merge(state,i,j)).items():out[pair]+=p/den
    return dict(out)

def msc_joint(stem_z,core_z):
    """Actual 8-tip binary MSC tree with four cherries and equal core edges.

    Each cherry's two singleton populations terminate at its root; a positive
    stem of length -log(stem_z) follows. Each balanced core internal edge is
    -log(core_z), giving total unrooted quartet length -2log(core_z).
    """
    arms=[]
    for i in range(4):
        u,v=1<<(2*i),1<<(2*i+1)
        arms.append({((u|v,),0,0):1-stem_z,((u,v),0,0):stem_z})
    pairs=[]
    for i,j in ((0,1),(2,3)):
        dist=defaultdict(F)
        for l,pl in arms[i].items():
            for r,pr in arms[j].items():
                for s,ps in finite_population(combine(l,r),core_z).items():dist[s]+=pl*pr*ps
        pairs.append(dist)
    joint=defaultdict(F)
    for l,pl in pairs[0].items():
        for r,pr in pairs[1].items():
            for out,po in root_joint(combine(l,r)).items():joint[out]+=pl*pr*po
    assert sum(joint.values())==1
    return dict(joint)

def moments(dist,score):
    mu=sum(p*score(x) for x,p in dist.items())
    return mu,sum(p*(score(x)-mu)**2 for x,p in dist.items())

def main():
    counts={"mgf_products":0,"kingman_transitions":0,"mixture_score_checks":0,
            "actual_msc_joint_laws":0,"actual_msc_score_checks":0}
    prod=F(1)
    for n in range(0,201):
        if n:prod*=F((n+2)*(n+1),n*(n+3))
        assert prod==F(3*(n+1),n+3)
        assert 0<=prod<3
        counts["mgf_products"]+=1
    for k in range(2,15):
        for z in (F(1,2),F(1,3),F(1,5),F(9,10)):
            row=[absorption(k,l,z) for l in range(1,k+1)]
            assert all(p>=0 for p in row) and sum(row)==1
            assert 1-row[0] <= F(3*(k-1),k+1)*z
            counts["kingman_transitions"]+=1
    for m in range(2,6):
        for s in (F(1,2),F(1,4),F(3,4)):
            p=(1-2*s/3,s/3,s/3)
            independent={x:__import__('functools').reduce(lambda a,i:a*p[i],x,F(1))
                         for x in product(range(3),repeat=m)}
            for r in (F(0),F(1,4),F(3,4),F(99,100)):
                mixed={x:(1-r)*mass for x,mass in independent.items()}
                for k in range(3):mixed[(k,)*m]+=r*p[k]
                for f in ((F(1),F(0),F(0)),(F(-2),F(1),F(4)),(F(0),F(2),F(1))):
                    mu=sum(pk*fk for pk,fk in zip(p,f));v=sum(pk*(fk-mu)**2 for pk,fk in zip(p,f))
                    for w in ((F(1),)*m,tuple(F(i+1) for i in range(m)),tuple(F(i%2) for i in range(m))):
                        W=sum(w);S=sum(a*a for a in w)
                        mean,var=moments(mixed,lambda x:sum(wi*f[k] for wi,k in zip(w,x)))
                        assert mean==W*mu
                        assert var==r*W*W*v+(1-r)*S*v
                        assert r*W*W*v<=var<=W*W*v
                        assert var<W*W*v if sum(bool(a) for a in w)>=2 else var==W*W*v
                        counts["mixture_score_checks"]+=1
    examples=[]
    for stem_z,core_z in product((F(1,2),F(1,4),F(1,16)),(F(1,2),F(2,3))):
        joint=msc_joint(stem_z,core_z)
        p=(1-2*core_z**2/3,core_z**2/3,core_z**2/3)
        for axis in (0,1):
            assert tuple(sum(prob for pair,prob in joint.items() if pair[axis]==i) for i in (1,2,3))==p
        r=(1-stem_z)**4
        for k in (1,2,3):assert joint[(k,k)]>=r*p[k-1]
        for f in ((F(1),F(0),F(0)),(F(-2),F(1),F(4)),(F(0),F(2),F(1))):
            mu=sum(pk*fk for pk,fk in zip(p,f));v=sum(pk*(fk-mu)**2 for pk,fk in zip(p,f))
            for w in ((F(1),F(1)),(F(2),F(3)),(F(1),F(0))):
                _,var=moments(joint,lambda pair:sum(wi*f[k-1] for wi,k in zip(w,pair)))
                assert r*sum(w)**2*v<=var<=sum(w)**2*v
                if all(w):assert var<sum(w)**2*v
                counts["actual_msc_score_checks"]+=1
        _,var=moments(joint,lambda pair:F(pair[0]==1)+F(pair[1]==1))
        examples.append({"exp_minus_stem":str(stem_z),"exp_minus_core_edge":str(core_z),
                         "variance_inflation":str(var/(2*p[0]*(1-p[0]))),
                         "certified_lower_bound":str(2*r)})
        counts["actual_msc_joint_laws"]+=1
    print(json.dumps({"checks":counts,"examples":examples},indent=2))

if __name__=="__main__":main()
