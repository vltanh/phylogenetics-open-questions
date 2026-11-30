#!/usr/bin/env python3
"""Independent exact combinatorial/probability checks and numerical metric diagnostics.

No Lean compiler is invoked; finite checks never substitute for unrestricted proofs.
"""
from __future__ import annotations
from itertools import combinations,product
from collections import Counter
from fractions import Fraction as Q
from math import sqrt
from random import Random
import json,sys
sys.dont_write_bytecode = True
from confidence import (canonical_clade,compatible,conflict_components,get_confidence_integer,
                        ceil_sqrt,evaluate,strict_margin_positive,strict_margin_negative)
import sympy as sp


def components_reference(clades):
    """Graph-theoretic independent recognition by nonadjacency transitivity."""
    n=len(clades); adj=lambda i,j: not compatible(clades[i],clades[j]);seen=set();comps=[]
    for i in range(n):
        if i in seen:continue
        c={i};change=True
        while change:
            old=len(c)
            c|={j for j in range(n) if any(adj(j,z) for z in c)}
            change=len(c)!=old
        seen|=c;comps.append(c)
    for c in comps:
        for a,b,d in product(c,repeat=3):
            if not adj(a,b) and not adj(b,d) and adj(a,d):return False
    return True


def squared_distance(p,r,q,s):
    """Exact rooted spider metric on a component."""
    if r==0:return s*s
    if s==0:return r*r
    if p==q:return (r-s)**2
    return (r+s)**2


def atomic_mean_spider(prob,rad,labels):
    cats=sorted(set(labels)); W=sum(prob,Q(0));assert W==1
    margins={p:sum((w*(x if lab==p else -x) for w,x,lab in zip(prob,rad,labels)),Q(0))
             for p in cats}
    pos=[p for p in cats if margins[p]>0]
    assert len(pos)<=1
    return (pos[0],margins[pos[0]]) if pos else (None,Q(0))


def check():
    rng=Random(30112026); counts=Counter()
    # Structural graph recognition, including unsupported universes.
    for n in (4,5):
        labels=list(range(n))
        clades=[tuple(x) for m in range(2,n) for x in combinations(labels,m)]
        for k in range(1,min(7,len(clades))+1):
            for t in range(150):
                s=tuple(rng.sample(clades,k));ref=components_reference(s)
                try:rec=conflict_components(s);ok=True
                except ValueError:rec=None;ok=False
                assert ok==ref
                if ok:
                    ids=set(i for group in rec for page in group for i in page)
                    assert ids==set(range(k))
                counts['independent_graph_recognition']+=1
    # Integer-only tail calculation and upward square root bounds.
    for m in range(1,100):
        for delta in (Q(1,20),Q(1,3),Q(1,1000)):
            k=get_confidence_integer(m,delta)
            assert 3*m <= (2**k)*delta
            assert k==0 or 3*m > (2**(k-1))*delta
            counts['dyadic_tail_bounds']+=1
    for v in range(30001):
        w=ceil_sqrt(v)
        assert (w-1)**2<v<=w*w if v else w==0
        counts['integer_sqrt_bounds']+=1
    # Exhaustive small finite iid law on a genuine 3-ray BHV star.
    ray_names=(0,1,2);atoms=((0,Q(1)),(1,Q(2)),(2,Q(3)))
    P=(Q(1,5),Q(3,5),Q(1,5));pop=atomic_mean_spider(P,[x for ray,x in atoms],list(ray_names))
    for n in (2,3,4,5,6):
        total=Q(0)
        for sequence in product(range(3),repeat=n):
            pr=Q(1)
            for i in sequence:pr*=P[i]
            sample_r=[atoms[i][1] for i in sequence]
            sample_pages=[atoms[i][0] for i in sequence]
            hat=atomic_mean_spider([Q(1,n)]*n,sample_r,sample_pages)
            delta=Q(1,20);k=get_confidence_integer(3,delta)
            R=Q(3);eps=R*Q(ceil_sqrt(2*k*n),n)
            # Exact law of contrasts, not a simulation.
            mean_marg={p:sum((w*(x if ray==p else -x) for w,(ray,x) in zip(P,atoms)),Q(0))
                       for p in ray_names}
            emp_marg={p:sum((Q(1,n)*(x if ray==p else -x) for ray,x in zip(sample_pages,sample_r)),Q(0))
                      for p in ray_names}
            good=all(abs(mean_marg[p]-emp_marg[p])<=eps for p in ray_names)
            if good:
                d2=squared_distance(pop[0],pop[1],hat[0],hat[1])
                assert d2<=(2*eps)**2
                total+=pr
                counts['scalar_deterministic_coverage_certificates']+=1
            counts['exact_sample_sequences']+=1
        assert total>=1-delta
        counts['exact_coverage_laws']+=1
    # Multipartite mean risk, independently from the confidence CLI.
    for dim in (1,2,3):
        for t in range(220):
            A=[Q(rng.randrange(0,5)) for _ in range(dim)]
            B=[Q(rng.randrange(0,5)) for _ in range(dim)]
            if not any(A):A[0]=Q(1)
            if not any(B):B[0]=Q(1)
            weights=(Q(rng.randrange(1,5)),Q(rng.randrange(1,5)))
            # Same-page risk expansion for candidate Y.
            Y=[Q(rng.randrange(0,5)) for _ in range(dim)]
            v=[sum((w*a for w,a in zip(weights,xy)),Q(0))
               for xy in zip(A,B)]
            obj=sum((w*sum(((x-y)**2 for x,y in zip(X,Y)),Q(0))
                     for w,X in zip(weights,(A,B))),Q(0))
            base=sum((w*sum((x*x for x in X),Q(0)) for w,X in zip(weights,(A,B))),Q(0))
            expansion=base+sum(weights)*sum((y*y for y in Y),Q(0))-2*sum((a*y for a,y in zip(v,Y)),Q(0))
            assert obj==expansion
            counts['exact_orthant_risk_expansions']+=1
    # Exact input recognition and algebraic example of K_{2,2}.
    with open(__file__.replace('verify.py','demo.json')) as f:data=json.load(f)
    report=evaluate(data)
    assert len(report['components'])==1
    assert len(report['components'][0]['pages'])==2
    assert all(len(p)==2 for p in report['components'][0]['pages'])
    assert report['components'][0]['selected_empirical_page']==0
    assert report['components'][0]['margin_descriptors'][0]['margin_exact']=='15/4 - sqrt(5)/4'
    assert Q(report['confidence_radius_squared'])>=0
    counts['algebraic_conflict_example']+=1
    # Strong real statistical certification for large n, no sampling error.
    big=dict(data)
    big['trees']=[{'splits':[{'clade':[0,1],'length':'3'},
                                {'clade':[0,1,2],'length':'4'}]}]*10000
    report=evaluate(big)
    c=report['components'][0]
    assert c['certified_population_page']==0 and c['certified_population_origin'] is False
    assert all(s['positive_population_split_certified'] for s in c['empirical_mean'])
    counts['positive_page_topology_certificates']+=1
    # Sticky origin certification, population mean may be a vertex.
    balanced=dict(data)
    balanced['trees']=[[{'splits':[{'clade':list(c),'length':'5'}]}]*2500 for c in [[0,1],[0,1,2],[0,3],[0,3,4]]]
    # Flatten the list of independent observation blocks.
    balanced['trees']=[obs for block in balanced['trees'] for obs in block]
    report=evaluate(balanced)
    assert report['components'][0]['certified_population_origin'] is True
    counts['sticky_origin_certificates']+=1
    # Reject unknown universe, impossible data and incorrectly estimated population cap.
    for mutate in ('unknown_split','negative_length','bad_cap'):
        d=json.loads(json.dumps(data))
        if mutate=='unknown_split':d['trees'][0]['splits'][0]['clade']=[1,2]
        if mutate=='negative_length':d['trees'][0]['splits'][0]['length']='-1'
        if mutate=='bad_cap':d['known_population_radial_bounds']=['1']
        try:evaluate(d)
        except ValueError:pass
        else:raise AssertionError('invalid case accepted: '+mutate)
        counts['invalid_input_rejections']+=1
    # The zero-data contamination impossibility is a rational calculation.
    for n in range(1,20):
        p=Q(1,2*n)
        assert (1-p)**n > Q(1,3)
        counts['unbounded_model_obstructions']+=1
    return dict(counts)

if __name__=='__main__':print(json.dumps(check(),indent=2,sort_keys=True))
