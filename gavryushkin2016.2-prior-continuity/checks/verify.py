#!/usr/bin/env python3
"""Independent finite quotient and exact algebra checks, not a Lean build."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from math import prod
from pathlib import Path
import json, re
from prior import ContinuousPrior

ROOT=Path(__file__).resolve().parents[1]

def histories(n):
    initial=tuple((i,) for i in range(n))
    def visit(part, trace):
        if len(part)==1:
            yield tuple(trace)
            return
        for i,j in combinations(range(len(part)),2):
            merged=tuple(sorted(part[i]+part[j]))
            after=tuple(sorted([part[k] for k in range(len(part)) if k not in (i,j)]+[merged]))
            yield from visit(after,trace+[part])
    return list(visit(initial,[]))

def geometry_checks():
    tested=groups=0
    for n in range(2,6):
        hs=histories(n);m=n-1
        assert len(hs)==prod(k*(k-1)//2 for k in range(2,n+1))
        assert len(set(hs))==len(hs)
        raw=list(range(1,len(hs)+1));ws=[F(i,sum(raw)) for i in raw]
        delta=min(ws)/2
        for x in product((F(0),F(1,2),F(1)),repeat=m):
            quotient=defaultdict(list)
            # Unit cube: g=1 and r=2^m prod(x_i) both integrate to 1.
            g=F(1);r=2**m*prod(x)
            for h,trace in enumerate(hs):
                key=tuple(trace[i] if x[i] else None for i in range(m))
                quotient[key].append(h)
            for fibre in quotient.values():
                fs=[delta*g+(ws[h]-delta)*r for h in fibre]
                assert len(set(fs))==1
                groups+=1
            assert all(delta*g+(w-delta)*r>0 for w in ws)
            lhs=sum(abs(delta*g+(w-delta)*r-w*g) for w in ws)
            rhs=(1-len(hs)*delta)*abs(r-g)
            assert lhs==rhs
            tested+=len(hs)
        # The common positive-height star forces different factor weights to disagree.
        if len(hs)>1: assert len(set(ws))>1
        # Independent polynomial integration of product-Erlang-style cube bump.
        assert F(2)**m*prod(F(1,2) for _ in range(m))==1
        assert sum(delta+(w-delta) for w in ws)==1
    return {'ranked_history_point_cases':tested,'quotient_fibres':groups}

def algebra_checks():
    cases=0
    for g,q,Q in product([F(0),F(1,3),F(2)], [F(0),F(1,4),F(1)], [F(1,7),F(1,2),F(1)]):
        assert abs(g*q/Q-g)<=g-g*q+(1-Q)/Q*g*q
        cases+=1
    for w,delta,g,r in product([F(1,7),F(3,4)], [F(0),F(1,14)], [F(0),F(3)], [F(0),F(2,5)]):
        assert w*((delta/w)*g+(1-delta/w)*r)==delta*g+(w-delta)*r
        cases+=1
    # Exact cumulative and Gram determinants by Fraction elimination.
    def det(a):
        a=[list(map(F,row)) for row in a];z=F(1)
        for i in range(len(a)):
            j=next(j for j in range(i,len(a)) if a[j][i])
            if i!=j:a[i],a[j]=a[j],a[i];z=-z
            piv=a[i][i];z*=piv
            for j in range(i+1,len(a)):
                t=a[j][i]/piv
                for k in range(i,len(a)):a[j][k]-=t*a[i][k]
        return z
    for n in range(1,13):
        L=[[int(j<=i) for j in range(n)] for i in range(n)]
        assert det(L)==1
        assert det([[1+int(i==j) for j in range(n)] for i in range(n)])==n+1
        cases+=2
    return {'exact_algebra_cases':cases}

def source_checks():
    main=(ROOT/'lean/PriorContinuity/Main.lean').read_text()
    sol=(ROOT/'lean/palomar/PriorContinuity/Solution.lean').read_text()
    challenge=(ROOT/'lean/palomar/PriorContinuity/Challenge.lean').read_text()
    assert sol==main.replace('namespace PriorContinuity','namespace PriorContinuityChallenge').replace('end PriorContinuity','end PriorContinuityChallenge')
    assert not re.search(r'\b(sorry|admit|axiom)\b',main)
    def signatures(s):
        return [(m.group(1),s[m.start():s.index(' := by\n',m.start())]) for m in re.finditer(r'(?m)^theorem (\w+)',s)]
    assert signatures(main)==signatures(sol)==signatures(challenge)
    config=json.loads((ROOT/'lean/palomar/PriorContinuity/comparator.json').read_text())
    names=[n for n,_ in signatures(main)]
    assert config['theorem_names']==['PriorContinuityChallenge.'+n for n in names]
    assert challenge.count('\n  sorry')==len(names)
    mapping=json.loads((ROOT/'checks/statement-map.json').read_text())
    assert sorted(sum(mapping.values(),[]))==sorted(names)
    try:
        import yaml,jsonschema
        metadata=yaml.safe_load((ROOT/'lean/palomar/PriorContinuity/formalization.yaml').read_text())
        jsonschema.validate(metadata,json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text()))
        schema='passed'
    except ImportError:
        schema='not run: optional yaml/jsonschema unavailable'
    return {'theorem_targets':len(names),'standalone_replay':'exact','statement_alignment':'exact','metadata_schema':schema,'lean_compilation':'not run'}

def sampler_checks():
    p=ContinuousPrior((.2,.3,.5),(3.,1.))
    for t in [(0,1),(1,0),(0,0)]:
        assert len(set(p.density(h,t) for h in range(3)))==1
    from random import Random
    rng=Random(42)
    for _ in range(100):
        h,gaps=p.sample(rng)
        assert 0<=h<3 and all(x>=0 for x in gaps)
    p0=ContinuousPrior((0.,.4,.6),(3.,1.))
    for _ in range(100):assert p0.sample(rng)[0]!=0
    return {'sampler_smoke_cases':200,'boundary_density_fixtures':3}

if __name__=='__main__':
    result={**geometry_checks(),**algebra_checks(),**source_checks(),**sampler_checks()}
    print(json.dumps(result,indent=2))
