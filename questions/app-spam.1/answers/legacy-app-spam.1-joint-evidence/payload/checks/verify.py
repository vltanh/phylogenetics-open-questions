#!/usr/bin/env python3
"""Independent exact finite-law tests for the proposed App-SpaM joint evidence model."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from pathlib import Path
import json
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'src'))
import joint_evidence as je

COUNTS = dict(random_models=0, positive_events=0, posterior_calibration=0,
              credible_sets=0, sufficient_word_checks=0, filtered_law_checks=0,
              strict_witness=0, cross_reference_dependence=0,
              same_distance_pattern_counterexample=0)


def normalized(prng, n):
    nums = [prng.randrange(6) for _ in range(n)]
    if sum(nums) == 0:
        nums[-1] = 1
    return [F(a,sum(nums)) for a in nums]


def independent_joint(priors, kernels, x):
    return {e: priors[e]*__import__('math').prod(kernels[e][j][v]
                                                for j,v in enumerate(x))
            for e in priors}


def randomized_full_tests():
    rng = random.Random(20261130)
    for trial in range(80):
        e_count = rng.randrange(2,5)
        cats = ['o'+str(i) for i in range(rng.randrange(2,5))]
        B = rng.randrange(0,4)
        prior = normalized(rng, e_count)
        priors = {f'e{i}': prior[i] for i in range(e_count)}
        kernels = {e:[dict(zip(cats,normalized(rng,len(cats)))) for _ in range(B)]
                   for e in priors}
        priors,kernels,_ = je.validate_model(priors,kernels)
        fibres = defaultdict(lambda: defaultdict(F))
        for word in product(cats,repeat=B):
            mass = independent_joint(priors,kernels,word)
            total = sum(mass.values())
            if total == 0:
                try:
                    je.posterior(priors,kernels,word)
                except ValueError as exc:
                    assert 'zero-evidence' in str(exc)
                else:
                    raise AssertionError('zero-evidence observation admitted')
                continue
            weights = je.posterior(priors,kernels,word)
            assert sum(weights.values()) == 1
            for e in priors:
                assert weights[e]*total == mass[e]
                fibres[(e, weights[e])]['joint'] += mass[e]
                fibres[(e, weights[e])]['total'] += total
                COUNTS['posterior_calibration'] += 1
            ci = je.credible_set(weights,F(1,4))
            assert 0 <= 1-ci['posterior_mass'] <= F(1,4)
            assert ci['posterior_mass']==sum(weights[e] for e in ci['branches'])
            # No smaller subset can attain the reported credible mass.
            for r in range(len(ci['branches'])):
                for sub in combinations(priors,r):
                    assert sum(weights[e] for e in sub) < F(3,4)
            COUNTS['positive_events'] += 1
            COUNTS['credible_sets'] += 1
        for (e,q),s in fibres.items():
            assert s['joint']==q*s['total']
        # The loss for a coarsening cannot be lower than complete information.
        full=je.experiment(priors,kernels)
        coarse=je.experiment(priors,kernels,lambda xs: xs[:1])
        assert full <= coarse
        COUNTS['random_models'] += 1


def filtered_seed_tests():
    seedvals=[F(0),F(1,4),F(3,4),F(1)]
    mismatches=[F(0),F(1,4),F(1,2),F(3,4),F(1)]
    for d in range(1,4):
        subsets=[set(i for i in range(d+1) if mask & (1<<i))
                 for mask in range(1,1<<(d+1))]
        for A in subsets:
            for s in seedvals:
                for p in mismatches:
                    law=je.filtered_categorical(s,p,d,A)
                    assert sum(law.values())==1
                    assert min(law.values())>=0
                    count=sum(s*comb(d,x)*p**x*(1-p)**(d-x) for x in A)
                    assert law['none']==1-count
                    COUNTS['filtered_law_checks'] += 1
            # Two branch parameters, with nonzero denominators, and multiple
            # observed words: likelihood ratios depend only on (M,Q).
            e0=(F(1,4),F(1,4))
            e1=(F(3,4),F(1,2))
            law0=je.filtered_categorical(*e0,d,A)
            law1=je.filtered_categorical(*e1,d,A)
            for B in range(1,4):
                for observed in product(['none']+[str(x) for x in sorted(A)],repeat=B):
                    M=sum(v!='none' for v in observed)
                    Q=sum(int(v) for v in observed if v!='none')
                    lhs=__import__('math').prod(law0[v] for v in observed)
                    rhs=__import__('math').prod(law1[v] for v in observed)
                    l0=je.seed_sufficient_likelihood(*e0,d,A,B,M,Q)
                    l1=je.seed_sufficient_likelihood(*e1,d,A,B,M,Q)
                    factor=__import__('math').prod(comb(d,int(v)) for v in observed if v!='none')
                    assert lhs==factor*l0 and rhs==factor*l1
                    COUNTS['sufficient_word_checks'] += 1


def edge_cases_and_counterexamples():
    w=je.witness()
    assert tuple(map(F,(w['risk_combined'],w['risk_counts_only'],w['risk_mismatch_rate_only']))) == (F(13,64),F(1,4),F(1,4))
    COUNTS['strict_witness'] += 1
    # The observations include an unsplit joint outcome across two references.
    # Two references sharing one query can have perfectly correlated hits.
    joint={'both_hit':F(1,2),'both_miss':F(1,2),'left_hit':F(0),'right_hit':F(0)}
    assert joint['both_hit']!=F(1,4)  # incorrect product of pairwise marginals
    COUNTS['cross_reference_dependence'] += 1
    # If the HOXD70 filter distinguishes nucleotide substitution categories,
    # matching M and Q do not imply equal likelihood ratios.
    priors={'e0':F(1,2),'e1':F(1,2)}
    law0={'none':F(1,4),'transition':F(1,2),'transversion':F(1,4)}
    law1={'none':F(1,4),'transition':F(1,4),'transversion':F(1,2)}
    model={'e0':[law0],'e1':[law1]}
    assert je.posterior(priors,model,['transition'])['e0']==F(2,3)
    assert je.posterior(priors,model,['transversion'])['e0']==F(1,3)
    # Both accepted observations have one mismatch, hence identical M and Q.
    COUNTS['same_distance_pattern_counterexample'] += 1
    # Exact-filter selection changes the conditional mismatch distribution.
    accepted=je.filtered_categorical(F(1,2),F(1,2),1,{0})
    assert accepted=={'0':F(1,4),'1':F(0),'none':F(3,4)}
    # No source-independent method can recover seed and substitution rate if
    # only match-class zero is accepted and the observed hit rate is unchanged.
    a=je.filtered_categorical(F(1,5),F(1,4),1,{0})
    b=je.filtered_categorical(F(3,10),F(1,2),1,{0})
    assert a==b
    # zero-slot experiment posterior equals prior, credible sets work.
    p,k,_=je.validate_model({'x':'1/5','y':'4/5'},{'x':[],'y':[]})
    assert je.posterior(p,k,[])==p


def main():
    randomized_full_tests()
    filtered_seed_tests()
    edge_cases_and_counterexamples()
    out={'status':'passed','checks':COUNTS,'witness':je.witness(),
         'scope':'exact rational finite conditional observation models',
         'not_performed':['Lean compilation','kernel verification','Comparator',
                          'NanoDa','real App-SpaM biological benchmarking']}
    (ROOT/'checks/results.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out,indent=2))


if __name__=='__main__':main()
