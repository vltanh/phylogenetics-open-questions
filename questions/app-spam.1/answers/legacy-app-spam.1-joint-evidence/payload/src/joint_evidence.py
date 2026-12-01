#!/usr/bin/env python3
"""Exact finite likelihood weights for joint filtered-spaced-word evidence.

This is a model-level proof of concept, NOT the App-SpaM sequence collector.
A categorical outcome can encode the *joint* filtered-spaced-word observations
against all references; it must not be factored across references unless the
actual observation model warrants that independence.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, factorial
import argparse
import json


def fraction(value):
    if isinstance(value, bool):
        raise TypeError('boolean is not a probability')
    return F(value)


def validate_model(priors, kernels):
    if not priors or set(priors) != set(kernels):
        raise ValueError('each branch must have a prior and kernel')
    priors = {e: fraction(v) for e, v in priors.items()}
    if any(v < 0 for v in priors.values()) or sum(priors.values()) != 1:
        raise ValueError('priors must be nonnegative and sum to one')
    slots = len(next(iter(kernels.values())))
    if any(len(s) != slots for s in kernels.values()):
        raise ValueError('every branch needs the same number of independent slots')
    support = None
    out = {}
    for edge, rows in kernels.items():
        cleaned = []
        for row in rows:
            if not row:
                raise ValueError('categorical law must not be empty')
            if support is None:
                support = set(row)
            if set(row) != support:
                raise ValueError('all slots and branches must share joint outcome alphabet')
            probs = {str(x): fraction(p) for x, p in row.items()}
            if any(p < 0 for p in probs.values()) or sum(probs.values()) != 1:
                raise ValueError('categorical laws must be nonnegative and normalized')
            cleaned.append(probs)
        out[edge] = cleaned
    return priors, out, sorted(support or [])


def prior_joint(priors, kernels, outcomes):
    if len(outcomes) != len(next(iter(kernels.values()))):
        raise ValueError('wrong number of observations')
    weights = {}
    for edge, prior in priors.items():
        v = prior
        for slot, value in enumerate(outcomes):
            v *= kernels[edge][slot][value]
        weights[edge] = v
    return weights


def posterior(priors, kernels, outcomes):
    mass = prior_joint(priors, kernels, outcomes)
    evidence = sum(mass.values())
    if not evidence:
        raise ValueError('zero-evidence observation under all candidate branches')
    return {edge: v/evidence for edge, v in sorted(mass.items())}


def credible_set(weights, error=F(1,20)):
    error = fraction(error)
    if not 0 <= error < 1 or sum(weights.values()) != 1:
        raise ValueError('error must be in [0,1), weights must sum to one')
    chosen = []
    mass = F(0)
    for edge, w in sorted(weights.items(), key=lambda x: (-x[1], x[0])):
        chosen.append(edge)
        mass += w
        if mass >= 1-error:
            break
    return {'branches': chosen, 'posterior_mass': mass, 'guaranteed_conditional_error': 1-mass}


def experiment(priors, kernels, projection=lambda xs: xs):
    """Exact Bayes risk of an information projection, by complete enumeration.

    Risk is the equal or unequal prior 0-1 loss attained by MAP using only the
    projected statistic. Exact finite state spaces only: exponential in slots.
    """
    priors, kernels, support = validate_model(priors, kernels)
    fibres = defaultdict(lambda: defaultdict(F))
    for values in product(support, repeat=len(next(iter(kernels.values())))):
        joint = prior_joint(priors, kernels, values)
        fibre = projection(values)
        for edge, mass in joint.items():
            fibres[fibre][edge] += mass
    return 1 - sum(max(fibres[key].values()) for key in fibres)


def filtered_categorical(seed, mismatch, d, accepted):
    """P(accepted x) = seed*Binomial(d,x;p), including score selection.

    Matched mask positions and the d remaining nucleotide indicators are
    conditionally independent. A is a common exact mismatch-count filter.
    The real HOXD70 identity-dependent filter requires richer categories.
    """
    seed, mismatch = fraction(seed), fraction(mismatch)
    if not 0 <= seed <= 1 or not 0 <= mismatch <= 1 or d < 1:
        raise ValueError('probabilities must be in [0,1], d>=1')
    accepted = set(accepted)
    if not accepted or any(x < 0 or x > d for x in accepted):
        raise ValueError('accepted mismatch classes must be nonempty subset of 0..d')
    q = {str(x): seed * comb(d, x) * mismatch**x * (1-mismatch)**(d-x)
         if x in accepted else F(0) for x in range(d+1)}
    q['none'] = 1-sum(q.values())
    assert sum(q.values()) == 1 and min(q.values()) >= 0
    return q


def seed_experiment(params, opportunities, d=1, accepted=None):
    """Create a shared-category independent-block model for a finite edge set."""
    accepted = range(d+1) if accepted is None else accepted
    priors = {e: fraction(row['prior']) for e, row in params.items()}
    kernels = {e: [filtered_categorical(row['seed'], row['mismatch'], d, accepted)
                   for _ in range(opportunities)] for e, row in params.items()}
    return validate_model(priors, kernels)[:2]


def seed_sufficient_likelihood(seed, mismatch, d, accepted, B, M, Q):
    """Branch-dependent factor in P(N_x), omitting branch-free multinomial factors.

    Supposes a common accepted mismatch-count filter A, iid opportunities,
    match probability seed, and Binomial(d,mismatch) prior to filtering.
    """
    seed, p = fraction(seed), fraction(mismatch)
    accepted = set(accepted)
    if not (0 <= M <= B and 0 <= Q <= d*M):
        raise ValueError('impossible statistic')
    Z = sum(comb(d,x)*p**x*(1-p)**(d-x) for x in accepted)
    return (1-seed*Z)**(B-M) * seed**M * p**Q * (1-p)**(d*M-Q)


def count_projection(outcomes):
    return sum(x != 'none' for x in outcomes)


def distance_projection(outcomes):
    M = count_projection(outcomes)
    return None if M == 0 else F(sum(int(x) for x in outcomes if x != 'none'), M)


def combined_projection(outcomes):
    M = count_projection(outcomes)
    return M, sum(int(x) for x in outcomes if x != 'none')


def witness():
    params = {'edge0': {'prior': '1/2', 'seed': '1/4', 'mismatch': '1/4'},
              'edge1': {'prior': '1/2', 'seed': '3/4', 'mismatch': '1/2'}}
    priors, kernels = seed_experiment(params, 2)
    full = experiment(priors, kernels)
    both = experiment(priors, kernels, combined_projection)
    count = experiment(priors, kernels, count_projection)
    dist = experiment(priors, kernels, distance_projection)
    assert (full, both, count, dist) == (F(13,64),F(13,64),F(1,4),F(1,4))
    return {'model': params, 'risk_full': str(full), 'risk_combined': str(both),
            'risk_counts_only': str(count), 'risk_mismatch_rate_only': str(dist)}


def json_rows(rows):
    return {k: str(v) for k,v in rows.items()}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--input', help='JSON model with priors, conditional kernels, observations, error')
    ap.add_argument('--example', action='store_true', help='print exact two-edge strict-improvement witness')
    args = ap.parse_args()
    if args.example:
        print(json.dumps(witness(), indent=2))
        return
    if not args.input:
        ap.error('provide --input or --example')
    with open(args.input, encoding='utf-8') as f:
        data = json.load(f)
    priors, kernels, _ = validate_model(data['priors'], data['kernels'])
    weights = posterior(priors, kernels, data['observations'])
    ci = credible_set(weights, F(data.get('error','1/20')))
    print(json.dumps({'posterior': json_rows(weights), 'credible_set':
                      {**ci, 'posterior_mass': str(ci['posterior_mass']),
                       'guaranteed_conditional_error': str(ci['guaranteed_conditional_error'])}}, indent=2))


if __name__ == '__main__':
    main()
