#!/usr/bin/env python3
"""Independent exact enumeration of draw sequences; no Monte Carlo checks."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from score import Design, aligned_pairs

ROOT=Path(__file__).resolve().parents[1]

def laws(denom):
    for a in range(denom+1):
        for b in range(denom-a+1):
            yield (F(a,denom),F(b,denom),F(denom-a-b,denom))


def enumerate_design(qs,ks):
    draws=[q for q,k in zip(qs,ks) for _ in range(k)]
    outcomes={}
    for path in product(range(3),repeat=len(draws)):
        mass=F(1)
        for j,q in zip(path,draws): mass*=q[j]
        key=frozenset(path)
        outcomes[key]=outcomes.get(key,F(0))+mass
    assert sum(outcomes.values())==1
    return outcomes


def main():
    designs=features=0
    for q1,q2 in product(laws(3),repeat=2):
        for ks in [(1,1),(1,2),(2,2)]:
            data={'states':['A','B','C'],'components':[
                {'draws':k,'probabilities':dict(zip('ABC',map(str,q)))}
                for q,k in zip((q1,q2),ks)],'target_mixture':['1/3','2/3']}
            d=Design(data)
            law=enumerate_design((q1,q2),ks)
            for j in range(3):
                pi=sum((mass for states,mass in law.items() if j in states),F(0))
                assert pi==d.inclusion[j]
            for event in product((F(0),F(1)),repeat=3):
                expect=F(0)
                for states,mass in law.items():
                    # Deliberately reconstruct the estimator independently.
                    estimate=sum((d.target[j]/d.inclusion[j]*event[j]
                                  for j in states if d.inclusion[j]),F(0))
                    expect+=mass*estimate
                assert expect==sum(p*h for p,h in zip(d.target,event))
                features+=1
            designs+=1
    # Exact source-data loss: the same support can arise from different multiplicities.
    p=F(1,3)
    distinct=p**3+F(1,2)*(1-p**3-(1-p)**3)
    assert distinct==F(10,27) and distinct!=p
    # All four Bernoulli parameter constraints cannot hold for one support rule.
    a,b,c=F(0),F(1),F(1,2)
    assert a*(1-p)**3+b*p**3+c*(1-p**3-(1-p)**3)!=p
    for n in range(3,31):
        for k in range(1,6):
            p=F(k,12)
            f=lambda m:(1+p**m-(1-p)**m)/2
            assert f(n)>p
            assert f(n+1)>f(n)
    for k in range(13):
        p=F(k,12)
        assert p*p+F(1,2)*(1-p*p-(1-p)**2)==p
    for file in ('stratified.json','range-obstruction.json'):
        data=json.loads((ROOT/'examples'/file).read_text()); d=Design(data)
        out=d.score(data['observed'],data['event'])
        assert out==d.score(data['observed']*3,data['event'])
        if file.startswith('range'):
            assert out['ht_estimate']=='3' and out['self_normalized_estimate']=='1'
    try:
        Design({'states':['A','B'],'components':[{'draws':1,'probabilities':{'A':1}}],
                'target':{'B':1}})
        raise AssertionError('uncovered target accepted')
    except ValueError: pass
    bad={'states':['A'],'components':[{'draws':1,'probabilities':{'A':1,'B':1}}],
         'target':{'A':1}}
    try:
        Design(bad)
        raise AssertionError('undeclared probability state accepted')
    except ValueError: pass
    original=['AC','AC','AC']
    changed=['A-C','AC-','AC-']
    assert {p for p in aligned_pairs(original) if p[:2]==(1,2)} <= aligned_pairs(changed)
    assert (0,1,2,2) not in aligned_pairs(changed)
    report={'exact_designs':designs,'event_expectation_identities':features,
            'inclusion_probability_identities':designs*3,'two_draw_parameters':13,'arbitrary_budget_drift_cases':140,
            'source_scope':'Explicit finite tables; no assertion about C++ HMM calibration',
            'status':'passed'}
    print(json.dumps(report,indent=2))

if __name__=='__main__': main()
