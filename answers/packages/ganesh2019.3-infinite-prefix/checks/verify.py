#!/usr/bin/env python3
"""Independent exact checks and literal-word coupling checks. No Lean is invoked."""
from __future__ import annotations
import argparse
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, log2
from pathlib import Path
import json
import random

P, S = F(3,4), F(1,64)

def site(bit: int, p=P, s=S):
    out=defaultdict(F)
    for flip, ins, new in product(range(2), repeat=3):
        weight=(s if flip else 1-s)*(p if ins else 1-p)*F(1,2)
        word=(bit^flip,)+(new,)*ins
        out[word]+=weight
    return dict(out)

def word_step(word, p=P, s=S):
    law={():F(1)}
    for bit in word:
        new=defaultdict(F)
        for a, wa in law.items():
            for b, wb in site(bit,p,s).items():
                new[a+b]+=wa*wb
        law=dict(new)
    return law

def concat_laws(left,right):
    out=defaultdict(F)
    for a,wa in left.items():
        for b,wb in right.items(): out[a+b]+=wa*wb
    return dict(out)

def negative_moment_distribution(depth,p):
    dist={1:F(1)}
    for _ in range(depth):
        nxt=defaultdict(F)
        for m,wm in dist.items():
            for b in range(m+1):
                nxt[m+b]+=wm*comb(m,b)*p**b*(1-p)**(m-b)
        dist=dict(nxt)
    return dist

def test_exact():
    counts=defaultdict(int)
    for r in range(13):
        for m in range(1,17):
            for z in range(m,2*m+1):
                lhs=F(m,z)**r
                rhs=2-F(z,m)+(F(z,m)-1)*F(1,2)**r
                assert lhs<=rhs
                counts['chord_instances']+=1
    for p,s in [(P,S),(F(2,3),F(1,32)),(F(7,8),F(1,128))]:
        for n in range(5):
            for w in product(range(2),repeat=n):
                d=word_step(w,p,s)
                assert sum(d.values())==1 and all(v>=0 for v in d.values())
                assert all(n<=len(z)<=2*n for z in d)
                assert sum(v*len(z) for z,v in d.items())==(1+p)*n
                for cut in range(n+1):
                    assert concat_laws(word_step(w[:cut],p,s),word_step(w[cut:],p,s))==d
                    counts['word_append_identities']+=1
                if n:
                    for r in range(1,9):
                        actual=sum(v*F(1,len(z))**r for z,v in d.items())
                        bound=(1-p+p*F(1,2)**r)*F(1,n)**r
                        assert actual<=bound
                        counts['word_inverse_bounds']+=1
                counts['literal_word_laws']+=1
    for p in [F(2,3),P,F(7,8),F(15,16)]:
        for h in range(7):
            d=negative_moment_distribution(h,p)
            assert sum(d.values())==1
            for r in range(1,13):
                actual=sum(w*F(1,z)**r for z,w in d.items())
                assert actual<=(1-p+p*F(1,2)**r)**h
                counts['branching_inverse_bounds']+=1
    for r in range(3,25):
        delta=F(1,2)**r; p=1-delta; s=delta/16
        assert 0<p<1 and 0<s<F(1,2)
        assert 2*(1-2*s)**2-(1+p)==delta/2+delta**2/32>0
        assert 1-p+p*F(1,2)**r==2*delta-delta**2
        assert 2*(1-p+p*F(1,2)**r)<F(2)**(2-r)
        assert ((1-p)*(1-s))**6>0
        counts['near_linear_parameters']+=1
    assert 1-P+P*F(1,2)**4==F(19,64)
    assert (1+P)/(1-2*S)**2==F(1792,961)<2
    assert ((1-P)*(1-S))**6==F(63,256)**6
    counts['explicit_constants']=3
    return counts

def leaf_first_bits(topology,root,flips,h):
    """Pure insertion cannot change first position. Literal binary broadcast oracle."""
    u=root^flips[0]; v=root^flips[1]
    mids=[u^flips[2],u^flips[3],v^flips[4],v^flips[5]]
    if topology: mids=[mids[0],mids[2],mids[1],mids[3]]
    if h==0: return tuple(mids)
    assert h==1
    return tuple(mids[j]^flips[6+2*j+b] for j in range(4) for b in range(2))

def exact_first_bit_laws():
    count=0; overlaps={}
    for h in (0,1):
        m=6+8*h
        ds=[defaultdict(F),defaultdict(F)]
        for root in (0,1):
            for flips in product(range(2),repeat=m):
                ones=sum(flips); wt=F(1,2)*S**ones*(1-S)**(m-ones)
                for t in (0,1): ds[t][leaf_first_bits(t,root,flips,h)]+=wt
                count+=1
        assert sum(ds[0].values())==sum(ds[1].values())==1
        overlap=sum(min(ds[0][w],ds[1][w]) for w in ds[0].keys()|ds[1].keys())
        assert overlap>=F(63,256)**6
        overlaps[str(h)]=str(overlap)
    return count,overlaps

def rng_for(seed,node):
    # Stable string seed; the same edge and site streams couple common subclades.
    return random.Random(f'{seed}:{node}')

def evolve(word,seed,node,quiet_first=False):
    rng=rng_for(seed,node)
    out=[]
    for i,bit in enumerate(word):
        flip=rng.randrange(64)==0
        ins=rng.randrange(4)!=0
        new=rng.randrange(2)
        if i==0 and quiet_first: flip=ins=False
        out.append(bit^flip)
        if ins: out.append(new)
    return tuple(out)

def subtree(word,depth,seed,node):
    if depth==0: return [word]
    return subtree(evolve(word,seed,node+'L'),depth-1,seed,node+'L')+\
           subtree(evolve(word,seed,node+'R'),depth-1,seed,node+'R')

def tree(word,depth,seed,topology,quiet_top):
    u=evolve(word,seed,'u',quiet_top); v=evolve(word,seed,'v',quiet_top)
    # Label four terminal top edges by observed clade; only their parent changes.
    parents=[u,u,v,v] if not topology else [u,v,u,v]
    roots=[evolve(parents[j],seed,f'top{j}',quiet_top) for j in range(4)]
    return [w for j in range(4) for w in subtree(roots[j],depth,seed,f'clade{j}')]

def test_literal_coupling():
    count=covered=0
    for h in range(5):
        for k in (1,2,4,8):
            for seed in range(16):
                rng=random.Random(seed+1000*k)
                word=tuple(rng.randrange(2) for _ in range(k))
                suffix=tuple(rng.randrange(2) for _ in range(5))
                t0=tree(word,h,seed,0,True); t1=tree(word,h,seed,1,True)
                family0=tree(word[:1],h,seed,0,True)
                family1=tree(word[:1],h,seed,1,True)
                assert family0==family1
                assert all(w[:len(f)]==f for w,f in zip(t0,family0))
                assert all(w[:len(f)]==f for w,f in zip(t1,family1))
                if all(len(f)>=k for f in family0):
                    assert [w[:k] for w in t0]==[w[:k] for w in t1]
                    covered+=1
                for t in (0,1):
                    a=tree(word,h,seed,t,False)
                    b=tree(word+suffix,h,seed,t,False)
                    assert [w[:k] for w in a]==[w[:k] for w in b]
                count+=1
    return count,covered

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    checks=dict(test_exact())
    checks['exact_first_bit_histories'], overlaps=exact_first_bit_laws()
    checks['literal_coupling_cases'],checks['covered_coupling_cases']=test_literal_coupling()
    out={'status':'passed','checks':checks,'exact_first_bit_overlaps':overlaps,
         'explicit_exponent':log2(F(32,19))/4,
         'lean_compiled':False,
         'note':'Finite checks support the all-size written proof; no statistical conclusion is inferred from simulation.'}
    text=json.dumps(out,indent=2)
    print(text)
    if args.output: args.output.write_text(text+'\n')
if __name__=='__main__': main()
