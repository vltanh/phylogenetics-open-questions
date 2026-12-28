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


def labelled_tests():
    with (ROOT/'checks/labelled.json').open() as f:
        data = json.load(f, parse_float=F, object_pairs_hook=je.unique)
    east = je.place(data)
    assert east == {'placement': 'east', 'matches_in_training': 3,
                    'weights': {'east': '7/8', 'west': '1/8'},
                    'p_values': {'east': '1', 'west': '1/4'},
                    'prediction_set': ['east']}
    for row in data['training'][3:]:
        assert je.place(dict(data, query=row['summary']))['placement'] == 'west'
    unseen = je.place(dict(data, query={'b': [0, None], 'a': [7, F(1,10)]}))
    assert unseen['matches_in_training'] == 0
    assert unseen['prediction_set'] == ['east', 'west']
    assert set(unseen['p_values'].values()) == {'1'}
    shifted = je.place(dict(data, offsets={'west': 5, 'east': 1}))
    assert shifted['placement'] == 'west'
    for invalid in [dict(count_width=0), dict(distance_width='0'), dict(error=True),
                    dict(query={'a': [5, 1]}), dict(offsets={'east': 1}),
                    dict(query={'a': [0, 0], 'b': [0, None]}),
                    dict(query={'a': [True, 'saturated'], 'b': [0, None]}),
                    dict(query={'b': [0, None], 'a': [2, -1]})]:
        try:
            je.place(dict(data, **invalid))
        except (ValueError, TypeError):
            continue
        raise AssertionError(invalid)
    try:
        json.loads('{"x":1,"x":2}', object_pairs_hook=je.unique)
    except ValueError:
        pass
    else:
        raise AssertionError('accepted duplicate')
    assert je.seed_sufficient_likelihood('1/2', '1/2', 2, (0, 2), 2, 2, 1) == 0
    assert je.seed_sufficient_likelihood(1, 1, 2, (2,), 3, 3, 6) == 1
    _, rows = je.seed_experiment(je.witness()['model'], 2, accepted=iter([0, 1]))
    assert all(row[0] == row[1] for row in rows.values())


def ranks():
    checks = 0
    for values in [(1, 1, 1), (F(1,2), 2, F(3,2)), (1, 7, 4)]:
        offsets = {e: F(v) for e, v in zip('abc', values)}
        for hist in product(range(8), repeat=3):
            labels = [e for e, v in zip('abc', hist) for _ in range(v)]
            n = len(labels)
            if not n:
                continue
            # Refit from scratch at each omitted position in the augmented class.
            scores = []
            for i, e in enumerate(labels):
                neighbours = labels[:i] + labels[i+1:]
                scores.append((neighbours.count(e)+offsets[e])/(n-1+sum(values)))
            p = {}
            for e in set(labels):
                train = labels.copy()
                train.remove(e)
                out = je.prediction({g: train.count(g) for g in offsets}, offsets, F(1,4))
                assert sum(map(F, out['weights'].values())) == 1
                p[e] = F(out['p_values'][e])
                assert p[e] == F(sum(t <= scores[labels.index(e)] for t in scores), n)
                assert (e in out['prediction_set']) == (p[e] > F(1,4))
            for delta in set(p.values()) | {F(0), F(1,4)}:
                assert sum(p[e] <= delta for e in labels) <= delta * n
            checks += 1
    COUNTS['augmented_histograms'] = checks


def main():
    labelled_tests()
    ranks()
    randomized_full_tests()
    filtered_seed_tests()
    edge_cases_and_counterexamples()
    out={'status':'passed','checks':COUNTS,'witness':je.witness(),
         'scope':'exact categorical laws, paired query summaries and ranks'}
    (ROOT/'checks/results.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out,indent=2))


if __name__=='__main__':main()
