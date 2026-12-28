#!/usr/bin/env python3
"""Independent exact checks. No numerical experiment is used as a general proof."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, isqrt
import json
from pathlib import Path

COUNTS={}
def count(k): COUNTS[k]=COUNTS.get(k,0)+1

def clade(n,a):
    return F(2*n,a*(a+1)*comb(n,a))
def split(n,a):
    b=n-a
    return clade(n,a)+clade(n,b)-F(2,(n-1)*comb(n,a))
def floor(n):
    a=n//2+1
    return clade(n,a)

@lru_cache(None)
def trees(mask):
    n=mask.bit_count()
    if n==1: return ((mask,F(1),frozenset()),)
    pivot=mask&-mask
    out=[]
    sub=(mask-1)&mask
    while sub:
        other=mask^sub
        if other and sub&pivot:
            rootmass=F(2,(n-1)*comb(n,sub.bit_count()))
            for _,pl,cl in trees(sub):
                for _,pr,cr in trees(other):
                    out.append((mask,rootmass*pl*pr,cl|cr|{sub,other}))
        sub=(sub-1)&mask
    return tuple(out)

def verify_trees(maxn=7):
    for n in range(3,maxn+1):
        full=(1<<n)-1
        law=trees(full)
        assert sum(p for _,p,_ in law)==1
        cp={i:F(0) for i in range(1,full)}
        sp={i:F(0) for i in range(1,full) if i<(full^i)}
        pair={}
        for _,p,cl in law:
            count('rooted_topologies')
            ss={min(i,full^i) for i in cl if 1<i.bit_count()<n-1}
            assert len(ss)==n-3
            for a in cl: cp[a]+=p
            for a in ss: sp[a]+=p
            for a,b in combinations(sorted(ss),2): pair[a,b]=pair.get((a,b),F(0))+p
            for a,b in combinations(cl,2):
                assert a&b in (0,a,b)
                count('laminar_pairs')
        for a,p in cp.items():
            assert p==clade(n,a.bit_count())
            count('clade_formulas')
        for a,p in sp.items():
            if 1<a.bit_count()<n-1:
                assert p==split(n,a.bit_count())
                count('split_formulas')
        for i in range(2,n-2):
            for j in range(i+1,n-1):
                if 2*(n-j)>n-i:
                    ai=min((1<<i)-1,full^((1<<i)-1))
                    aj=min((1<<j)-1,full^((1<<j)-1))
                    pij=pair.get(tuple(sorted((ai,aj))),F(0))
                    assert pij*comb(n-i,j-i)<=split(n,i)
                    count('exchangeable_collision_bounds')
    trees.cache_clear()

def verify_scalar():
    for n in range(4,301):
        vals=[clade(n,a) for a in range(1,n)]
        assert floor(n)==min(vals)
        m=n//2
        assert floor(n)==F(4 if n%2==0 else 2,(m+2)*comb(2*m,m))
        count('exact_minima')
    for a in range(2,41):
        for b in range(1,41):
            h=clade(a+b,a)
            aa=clade(a+b-1,a-1)
            bb=clade(a+b-1,a) if b>1 else F(1)
            assert comb(a,2)*(aa-h)+comb(b,2)*(bb-h)-a*b*h==0
            for k in range(b+1):
                drift=comb(a,2)*(aa-h)+comb(k,2)*(bb-h)-a*k*h
                assert drift>=0
                if b>1:
                    cert=(b-k)*(a-F((b+k-1)*(a-1),2*b))*h
                    assert drift==cert
                count('generator_certificates')
    for m in range(16,1001):
        r=isqrt(m)//4
        center=comb(2*m,m)
        u=F(16,m*center)
        for s in range(r+1):
            assert F(comb(2*m,m+s),center)>=1-F(2*s*s,m)
            assert split(2*m,m+s)<=u
            if s:
                assert comb(m,s)>=m
            count('central_window_certificates')


def verify_moments():
    # Arbitrary dependent hits within each locus, iid loci, 3 target events.
    for weights in [(1,)*8,(1,2,3,4,5,6,7,8),(3,0,1,0,0,4,0,2)]:
        total=sum(weights); law={s:F(w,total) for s,w in enumerate(weights)}
        p=[sum(w for s,w in law.items() if s>>i&1) for i in range(3)]
        pij={(i,j):sum(w for s,w in law.items() if s>>i&1 and s>>j&1)
             for i in range(3) for j in range(3)}
        dist={7:F(1)}
        for k in range(11):
            fail=sum(w for s,w in dist.items() if s)
            e1=sum(w*s.bit_count() for s,w in dist.items())
            e2=sum(w*s.bit_count()**2 for s,w in dist.items())
            assert e1==sum((1-v)**k for v in p)
            assert e2==sum((1-p[i]-p[j]+pij[i,j])**k for i in range(3) for j in range(3))
            assert fail<=sum((1-v)**k for v in p)
            assert e1*e1<=fail*e2
            count('iid_moment_identities')
            nxt={}
            for a,wa in dist.items():
                for h,wh in law.items(): nxt[a&~h]=nxt.get(a&~h,F(0))+wa*wh
            dist=nxt


def verify_examples():
    # Actual five-taxon limiting rooted topology ((star(A1,A2,A3),B1),B2).
    # The first four lineages coalesce completely before B2 arrives.
    q=sum(p for _,p,cl in trees(15) if 7 in cl)
    assert q==F(1,6)<split(5,3)==F(1,5)
    count('nonmonotone_split_counterexample')

if __name__=='__main__':
    verify_trees();verify_scalar();verify_moments();verify_examples()
    print(json.dumps({'status':'passed','checks':COUNTS},indent=2))
