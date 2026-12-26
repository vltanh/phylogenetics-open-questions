#!/usr/bin/env python3
"""Independent exact certificates; no Lean execution or floating-point oracle."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json, random
import sympy as sp
from pooling import Atom, Study, identified_interval, pooled_witness, study_witness

counts = Counter()


def eq(a,b):
    assert sp.simplify(a-b) == 0, (a,b)


def le(a,b):
    assert sp.simplify(b-a).is_nonnegative is True, (a,b)


def dist(j,r,k,s):
    return abs(r-s) if j == k else r+s


def risk(law,j,r):
    return sp.simplify(sum(a.weight*dist(j,r,a.ray,a.radius)**2 for a in law))


def scores(law,pages):
    # Direct signed-observation sum, independent of the bound implementation.
    return [sp.simplify(sum(a.weight*a.radius*(1 if a.ray == j else -1) for a in law))
            for j in range(pages)]


def mean(law,pages):
    fs = scores(law,pages)
    winners = [j for j, f in enumerate(fs) if f.is_positive is True]
    assert len(winners) <= 1
    if not winners:
        for f in fs: le(f,0)
        return 0,sp.Integer(0)
    return winners[0],fs[winners[0]]


def certify_law(law,pages):
    eq(sum(a.weight for a in law),1)
    for a in law:
        le(0,a.weight);le(0,a.radius);assert 0 <= a.ray < pages
    j,r = mean(law,pages)
    fs = scores(law,pages)
    Q = sum(a.weight*a.radius**2 for a in law)
    for k in range(pages):
        for t in [sp.Integer(0), sp.Rational(1,2), sp.Integer(7)]:
            eq(risk(law,k,t), Q+t*t-2*t*fs[k])
            le(risk(law,j,r),risk(law,k,t))
    counts['law_certificates'] += 1
    return j,r,sp.simplify(risk(law,j,r))


def certify_summary(law,s,pages):
    j,r,v = certify_law(law,pages)
    eq(r,s.radius);eq(v,s.variance)
    if r != 0: assert j == s.ray


def mixture(laws,weights):
    return [Atom(sp.simplify(w*a.weight),a.ray,a.radius)
            for law,w in zip(laws,weights) for a in law]


def check_case(studies,weights,pages):
    bounds = identified_interval(studies,weights,pages)
    lo,hi = bounds['interval']
    for theta in [sp.Integer(0),sp.Rational(1,3),sp.Rational(2,3),sp.Integer(1)]:
        t = sp.simplify((1-theta)*lo+theta*hi)
        laws = pooled_witness(studies,weights,pages,t)
        for law,s in zip(laws,studies):
            assert len(law) <= 3
            certify_summary(law,s,pages)
        j,r,v = certify_law(mixture(laws,weights),pages)
        eq(r,t)
        if t != 0: assert j == bounds['ray']
        counts['attained_points'] += 1
    counts['summary_cases'] += 1


for pages in [3,4,7]:
    for rays in [(0,0),(0,1),(1,2)]:
        for radii in [(0,0),(0,1),(1,0),(1,1),(2,1)]:
            for variances in [(0,0),(4-radii[0]**2,9-radii[1]**2)]:
                studies=[Study(rays[i],radii[i],variances[i]) for i in range(2)]
                check_case(studies,[sp.Rational(3,4),sp.Rational(1,4)],pages)

# A focused nonsquare case exercises exact algebraic, rather than rounded,
# endpoints without expanding the regression suite into a symbolic benchmark.
check_case([Study(0,2,0),Study(1,1,1)],[sp.Rational(3,4),sp.Rational(1,4)],3)

# The zero-mean, positive-variance, target-zero boundary requires M > 0.
for pages in [3,5]:
    law=study_witness(Study(0,0,9),1,0,pages)
    certify_summary(law,Study(0,0,9),pages)
    eq(scores(law,pages)[1],0)
    assert any(a.radius != 0 and a.weight != 0 for a in law)
    counts['origin_boundary_cases'] += 1

# Same intrinsic mean, variance, and own-base signed-log covariance.
p1=[Atom(sp.Integer(1),0,sp.Integer(1))]
pplus=[Atom(sp.Rational(1,9),1,sp.Integer(9)),Atom(sp.Rational(8,9),1,sp.Integer(0))]
pminus=[Atom(sp.Rational(2,3),1,sp.Integer(3)),Atom(sp.Rational(1,3),2,sp.Integer(3))]
for p in [pplus,pminus]:
    certify_summary(p,Study(1,1,8),3)
    # The log at (B,1) is folded_B(X)-1.
    logs=[((a.radius if a.ray==1 else -a.radius)-1,a.weight) for a in p]
    eq(sum(x*w for x,w in logs),0);eq(sum(x*x*w for x,w in logs),8)
eq(mean(mixture([p1,pplus],[sp.Rational(3,4),sp.Rational(1,4)]),3)[1],sp.Rational(1,2))
eq(mean(mixture([p1,pminus],[sp.Rational(3,4),sp.Rational(1,4)]),3)[1],0)
counts['same_summary_counterexamples']=1

# Arbitrary finite laws give independently computed compatible summaries.
rng=random.Random(201903)
for pages in [2,3,6]:
    laws=[]
    for _ in range(24):
        raw=[rng.randrange(1,8) for _ in range(4)];den=sum(raw)
        law=[Atom(sp.Rational(w,den),rng.randrange(pages),sp.Rational(rng.randrange(0,10),3)) for w in raw]
        certify_law(law,pages);laws.append(law)
    for a,b in zip(laws[::2],laws[1::2]):
        ja,ra,va=certify_law(a,pages);jb,rb,vb=certify_law(b,pages)
        weights=[sp.Rational(2,5),sp.Rational(3,5)]
        jp,rp,_=certify_law(mixture([a,b],weights),pages)
        if pages==2:
            signed=weights[0]*ra*(1 if ja==0 else -1)+weights[1]*rb*(1 if jb==0 else -1)
            eq(rp,abs(signed))
            if rp!=0: assert jp==(0 if signed>0 else 1)
            counts['line_cases']+=1
        else:
            bounds=identified_interval([Study(ja,ra,va),Study(jb,rb,vb)],weights,pages)
            le(bounds['interval'][0],rp);le(rp,bounds['interval'][1])
            if rp!=0:assert jp==bounds['ray']
            counts['arbitrary_support_bounds']+=1
        sa,sb=scores(a,pages),scores(b,pages)
        eta=max(abs(x-y) for x,y in zip(sa,sb))
        le(dist(ja,ra,jb,rb),eta)
        counts['score_stability_pairs']+=1

# Explicit split-system certificates for arbitrarily many independent tripods.
# Each triple is attached to a shared backbone; an extra outgroup converts the
# rooted clusters to unrooted splits with a common distinguished side.
def compatible(a,b):
    return not (a & b) or a <= b or b <= a
for factors in [1,2,3,5,10,20]:
    groups=[frozenset(range(3*i,3*i+3)) for i in range(factors)]
    local=[[frozenset(x) for x in combinations(g,2)] for g in groups]
    shared=groups+[frozenset().union(*groups[:i]) for i in range(2,factors)]
    for choices in local:
        assert all(not compatible(a,b) for a,b in combinations(choices,2))
    for i,j in combinations(range(factors),2):
        assert all(compatible(a,b) for a in local[i] for b in local[j])
    assert all(compatible(a,b) for a in shared for choices in local for b in choices)
    assert all(compatible(a,b) for a,b in combinations(shared,2))
    counts['BHV_split_certificates']+=1

result={'status':'passed','arithmetic':'exact SymPy rational/algebraic expressions',
        'counts':dict(sorted(counts.items())),
        'scope':'regression and construction certificates; not a proof by enumeration',
        'Lean_compilation':'not run','Comparator':'not run','NanoDa':'not run'}
path=Path(__file__).resolve().parent/'results.json'
path.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
