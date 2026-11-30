#!/usr/bin/env python3
"""Independent, exact checks of the paper's algebra and small MSC instances.

No Lean process is invoked. Decimal transcendental comparisons are diagnostics;
all recurrence, probability-normalization and MSC-envelope comparisons are exact.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial
from collections import defaultdict
from decimal import Decimal, localcontext
import json
from bounds import (tables, histogram, tree_stats, factor_ratio,
                    linear_log_ratio_bracket, certificate_cdf_bracket,
                    root_cdf_survival, refined_grid_bound)
from coalescent import node, labels, pmf


@lru_cache(None)
def shapes(n):
    if n==1:return (0,)
    out=set()
    for k in range(1,n):
        for a in shapes(k):
            for b in shapes(n-k):out.add(node(a,b))
    return tuple(sorted(out,key=repr))


def shape_weight(t):
    if t==0:return Q(1)
    a,b=t;n=tree_stats(t)[0]
    return (1 if a==b else 2)*shape_weight(a)*shape_weight(b)/(n-1)


def ranked_instance(n, mode, q):
    """Build an ultrametric species tree from a deterministic merger order.

    q[j]=exp(-duration of interval j). Thus all arithmetic is rational.
    Multiple merger orders, including combs and balanced shapes, are exercised.
    """
    active=list(range(n));created={i:None for i in active};parents={}
    for j in range(n-1):
        if mode==0:i,k=0,1
        elif mode==1:i,k=len(active)-2,len(active)-1
        else:
            active.sort(key=lambda t:(len(labels(t)),repr(t)));i,k=0,1
        a,b=active[i],active[k];t=node(a,b)
        parents[a]=j;parents[b]=j;created[t]=j
        active=[x for z,x in enumerate(active) if z not in (i,k)]+[t]
    s=active[0];qs={}
    for t,start in created.items():
        if start is None or t==s:continue
        qs[labels(t)]=Q(1)
        for j in range(start,parents[t]):qs[labels(t)]*=q[j]
    return s,qs


def main():
    M,A,_=tables(100)
    shape_count=0
    for n in range(1,13):
        h=defaultdict(Q)
        for t in shapes(n):h[tree_stats(t)[1]]+=shape_weight(t)
        assert dict(h)==histogram(n)
        assert sum(h.values())==1 and max(h)==M[n]
        assert sum(r*p for r,p in h.items())==Q(A[n],factorial(n-1))
        shape_count+=len(shapes(n))
    pmf_entries=0;certificates=0;msc_instances=0
    for n in range(4,7):
        Z=1
        for j in range(2,n+1):Z*=comb(j,2)
        for mode in range(3):
            for base in (Q(3,4),Q(999,1000)):
                q=[base-Q(j,100000) for j in range(n-2)]
                s,qs=ranked_instance(n,mode,q)
                dist=pmf(s,qs);assert sum(dist.values())==1
                no_pre=Q(1)
                for clade,z in qs.items():no_pre*=z**comb(len(clade),2)
                all_survive=Q(1)
                for z in q:all_survive*=z**comb(n,2)
                for g,p in dist.items():
                    star=Q(tree_stats(g)[1],Z)
                    assert no_pre*star<=p<=(no_pre/all_survive)*star
                    pmf_entries+=1
                if all_survive>Q(tree_stats(s)[1],M[n]):
                    rival=max((g for g in dist if tree_stats(g)[1]==M[n]),key=repr)
                    assert dist[rival]>dist[s];certificates+=1
                msc_instances+=1
    for K in range(1,20):
        for h in range(1,50):
            assert K*h*(h<=K)+h*h >= (K+1)*h
    bernoulli_checks=0
    for m in range(1,8):
        for z in (Q(0),Q(1,7),Q(2,3),Q(1)):
            p=sum(z**sum(bits)*(1-z)**(m+1-sum(bits))
                  for bits in product((0,1),repeat=m+1) if sum(bits)<=1)
            assert p==root_cdf_survival(m+2,z);bernoulli_checks+=1
    bracket_checks=0
    with localcontext() as ctx:
        ctx.prec=90
        for theta in (Q(1,2),Q(3,7),Q(1,10000),Q(99,100)):
            for steps in (1,4,16):
                linear_log_ratio_bracket(theta,steps)
                factors=factor_ratio(theta,steps);p=Q(1)
                for r in factors:p*=r
                assert p==1/theta
                for n in (4,8,20):
                    rate=Q(10)
                    lo,hi=certificate_cdf_bracket(n,rate,theta,steps,64)
                    d=lambda x:Decimal(x.numerator)/Decimal(x.denominator)
                    z=(d(theta).ln()*d(rate)/Decimal(comb(n,2))).exp()
                    actual=(1-z)**(n-2)*(1+(n-2)*z)
                    assert d(lo)<=actual<=d(hi);bracket_checks+=1
    examples=[refined_grid_bound(n,Q(rate),16,8,32)
              for n,rate in ((4,1),(8,10),(8,100),(20,100),(20,1000),(50,1000),(50,10000),(100,10000))]
    print(json.dumps({'status':'PASS','unordered_shapes_checked':shape_count,
                      'msc_instances':msc_instances,'msc_topology_probabilities_checked':pmf_entries,
                      'positive_height_certificates_checked':certificates,
                      'bernoulli_identities_checked':bernoulli_checks,
                      'decimal_bracket_diagnostics':bracket_checks,
                      'examples':examples,'lean_compilation':'not performed'},indent=2))


if __name__=='__main__':main()
