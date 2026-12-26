#!/usr/bin/env python3
"""Place queries from labelled count and distance summaries or a supplied joint law."""
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb
import argparse
import json


def fraction(value):
    if isinstance(value, bool):
        raise TypeError('boolean is not a probability')
    return F(value)


def validate_model(priors, kernels):
    if not named(priors) or not named(kernels) or set(priors) != set(kernels):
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
            if not named(row):
                raise ValueError('categorical law must not be empty')
            if support is None:
                support = set(row)
            if set(row) != support:
                raise ValueError('all slots and branches must share joint outcome alphabet')
            probs = {x: fraction(p) for x, p in row.items()}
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
    weights = {e: fraction(v) for e, v in weights.items()}
    if not 0 <= error < 1 or sum(weights.values()) != 1 or min(weights.values()) < 0:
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
    projected statistic. Exact enumeration costs exponential time in the number of slots.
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
    if not 0 <= seed <= 1 or not 0 <= mismatch <= 1 or type(d) is not int or d < 1:
        raise ValueError('probabilities must be in [0,1], d>=1')
    accepted = tuple(accepted)
    if not accepted or any(type(x) is not int or x < 0 or x > d for x in accepted):
        raise ValueError('accepted mismatch classes must be nonempty subset of 0..d')
    accepted = set(accepted)
    q = {str(x): seed * comb(d, x) * mismatch**x * (1-mismatch)**(d-x)
         if x in accepted else F(0) for x in range(d+1)}
    q['none'] = 1-sum(q.values())
    assert sum(q.values()) == 1 and min(q.values()) >= 0
    return q


def seed_experiment(params, opportunities, d=1, accepted=None):
    """Create a shared-category independent-block model for a finite edge set."""
    if type(opportunities) is not int or opportunities < 0 or type(d) is not int or d < 1:
        raise ValueError('invalid opportunity count or word size')
    accepted = range(d+1) if accepted is None else tuple(accepted)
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
    accepted = tuple(accepted)
    filtered_categorical(seed, p, d, accepted)
    accepted = set(accepted)
    if not all(type(x) is int for x in (B, M, Q)) or not (0 <= M <= B and 0 <= Q <= d*M):
        raise ValueError('impossible statistic')
    lo, hi = min(accepted), max(accepted)
    if not M*lo <= Q <= M*hi:
        return F(0)
    if len(accepted) != hi-lo+1:
        # Padding with the minimum class reduces reachability to a coin problem.
        target = Q-M*lo
        least = [0]
        for r in range(1, target+1):
            least.append(1 + min((least[r-x+lo] for x in accepted if lo < x <= lo+r),
                                 default=M))
        if least[target] > M:
            return F(0)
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


def unique(pairs):
    result = {}
    for k, v in pairs:
        if k in result:
            raise ValueError(f'duplicate key {k!r}')
        result[k] = v
    return result


def named(data):
    return (isinstance(data, dict) and data
            and all(isinstance(x, str) and x.strip() for x in data))


def joint_key(summary, refs, count_width, distance_width):
    """Partition complete queries by the paired summaries in reference order."""
    if not named(summary) or set(summary) != set(refs):
        raise ValueError('reference identifiers must agree')
    key = []
    for ref in refs:
        pair = summary[ref]
        if not isinstance(pair, (list, tuple)) or len(pair) != 2:
            raise ValueError('expected [count, distance]')
        hits, distance = pair
        if type(hits) is not int or hits < 0:
            raise ValueError('hit count must be a nonnegative integer')
        if hits == 0:
            if distance is not None:
                raise ValueError('zero hits require null distance')
            key.append((0, None))
            continue
        if distance != 'saturated':
            distance = fraction(distance)
            if distance < 0:
                raise ValueError('negative distance')
            distance = distance // distance_width
        key.append((1 + (hits-1)//count_width, distance))
    return tuple(key)


def prediction(counts, offsets, error):
    """Rank every candidate in its own augmented histogram, including score ties."""
    scores = {e: counts.get(e, 0) + offsets[e] for e in offsets}
    total = sum(scores.values())
    weights = {e: v / total for e, v in scores.items()}
    ordered = sorted(scores, key=scores.get)
    levels = [scores[e] for e in ordered]
    cumulative = [0]
    for e in ordered:
        cumulative.append(cumulative[-1] + counts.get(e, 0))
    n = cumulative[-1]
    p = {e: F(1 + cumulative[bisect_right(levels, v+1)], n+1)
         for e, v in scores.items()}
    return {'matches_in_training': n, 'weights': json_rows(weights),
            'placement': min(scores, key=lambda e: (-scores[e], e)),
            'p_values': json_rows(p),
            'prediction_set': sorted(e for e in p if p[e] > error)}


def place(data):
    """Fit and predict on a fixed tree using paired summaries for complete queries."""
    if not {'training', 'offsets', 'query'} <= data.keys() or data.keys() - {
            'training', 'offsets', 'query', 'count_width', 'distance_width', 'error'}:
        raise ValueError('invalid fields for labelled prediction')
    if not named(data['query']) or not named(data['offsets']):
        raise ValueError('expected reference names and candidate edge IDs')
    if not isinstance(data['training'], list):
        raise ValueError('training must be an array')
    refs = sorted(data['query'])
    offsets = {e: fraction(v) for e, v in data['offsets'].items()}
    width = data.get('count_width', 1)
    step = fraction(data.get('distance_width', '1/10'))
    error = fraction(data.get('error', '1/20'))
    if type(width) is not int or width <= 0 or step <= 0:
        raise ValueError('use a positive integer count width and positive distance width')
    if min(offsets.values()) <= 0 or not 0 <= error < 1:
        raise ValueError('use positive offsets and an error in [0,1)')
    key = joint_key(data['query'], refs, width, step)
    counts = Counter()
    for row in data['training']:
        if (not isinstance(row, dict) or set(row) != {'edge', 'summary'}
                or row['edge'] not in offsets):
            raise ValueError('each labelled query needs a known edge and a summary')
        if joint_key(row['summary'], refs, width, step) == key:
            counts[row['edge']] += 1
    return prediction(counts, offsets, error)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--input', help='JSON labelled queries or supplied joint law')
    ap.add_argument('--example', action='store_true', help='print exact two-edge strict-improvement witness')
    args = ap.parse_args()
    if args.example:
        print(json.dumps(witness(), indent=2))
        return
    if not args.input:
        ap.error('provide --input or --example')
    with open(args.input, encoding='utf-8') as f:
        data = json.load(f, parse_float=F, object_pairs_hook=unique)
    if 'training' in data:
        print(json.dumps(place(data), indent=2))
        return
    if not {'priors', 'kernels', 'observations'} <= data.keys() or data.keys() - {
            'priors', 'kernels', 'observations', 'error'}:
        ap.error('invalid fields for a supplied joint law')
    priors, kernels, _ = validate_model(data['priors'], data['kernels'])
    weights = posterior(priors, kernels, data['observations'])
    ci = credible_set(weights, data.get('error','1/20'))
    print(json.dumps({'posterior': json_rows(weights), 'credible_set':
                      {**ci, 'posterior_mass': str(ci['posterior_mass']),
                       'guaranteed_conditional_error': str(ci['guaranteed_conditional_error'])}}, indent=2))


if __name__ == '__main__':
    main()
