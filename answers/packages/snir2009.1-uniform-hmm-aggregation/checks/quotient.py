#!/usr/bin/env python3
"""Exact rational reference compiler for the three switching-cube families.

Input JSON: r, family ('symmetric', 'directed', 'source'), initial, and sites.
Each site has weights (one per event) and emissions (one per original state).
A site applies a transition, then its emission. Use zero first-site weights for
the usual HMM convention. Fractions are strings or integers, never floats.

This is reference code, independently checked against literal state matrices;
it is not extracted from Lean. Maximal symmetric-period search is exponential.
"""

from fractions import Fraction as F
import argparse
import json
import sys


def fraction(x):
    if isinstance(x, float):
        raise ValueError('Use rational strings or integers, not binary floats.')
    return F(x)


def event_maps(r, family):
    states = range(1 << r)
    if family == 'symmetric':
        return [[x ^ (1 << i) for x in states] for i in range(r)]
    if family == 'directed':
        return [[(x & ~(1 << i)) | (b << i) for x in states]
                for i in range(r) for b in (0, 1)]
    if family == 'source':
        return [[x ^ (1 << i) if x == a else x for x in states]
                for a in states for i in range(r)]
    raise ValueError('Unknown event family.')


def canonical_labels(values):
    seen = {}
    return [seen.setdefault(v, len(seen)) for v in values]


def compile_labels(r, family, signatures):
    """Coarsest quotient valid for every parameter vector in the named family."""
    n = 1 << r
    if len(signatures) != n:
        raise ValueError('Expected exactly 2**r emission signatures.')
    if family == 'symmetric':
        periods = [h for h in range(n)
                   if all(signatures[x] == signatures[x ^ h] for x in range(n))]
        return canonical_labels([min(x ^ h for h in periods) for x in range(n)])
    if family == 'directed':
        essential = [i for i in range(r)
                     if any(signatures[x] != signatures[x ^ (1 << i)]
                            for x in range(n))]
        return canonical_labels([tuple((x >> i) & 1 for i in essential)
                                 for x in range(n)])
    if family == 'source':
        return [0] * n if len(set(signatures)) == 1 else list(range(n))
    raise ValueError('Unknown event family.')


def certify(events, labels, signatures):
    """Return quotient events or an explicit conflicting pair of original states."""
    m = max(labels) + 1
    reps = [None] * m
    for x, c in enumerate(labels):
        if reps[c] is None:
            reps[c] = x
    if any(x is None for x in reps):
        raise ValueError('Block labels must be consecutive nonnegative integers.')
    for x, c in enumerate(labels):
        y = reps[c]
        if signatures[x] != signatures[y]:
            return {'ok': False, 'kind': 'emission', 'states': [x, y]}
    quotient = []
    for j, f in enumerate(events):
        g = [labels[f[x]] for x in reps]
        for x, c in enumerate(labels):
            if labels[f[x]] != g[c]:
                return {'ok': False, 'kind': 'event', 'event': j,
                        'states': [x, reps[c]],
                        'target_blocks': [labels[f[x]], g[c]]}
        quotient.append(g)
    return {'ok': True, 'events': quotient, 'representatives': reps}


def row_matrix(events, weights, n):
    p = [[F(0) for _ in range(n)] for _ in range(n)]
    for x in range(n):
        p[x][x] = 1 - sum(weights)
        for w, f in zip(weights, events):
            p[x][f[x]] += w
        if any(v < 0 for v in p[x]) or sum(p[x]) != 1:
            raise ValueError('The supplied event weights do not give a stochastic row.')
    return p


def validate_weights(events, weights, n):
    """Check stochasticity without allocating a dense transition matrix.

    Off-diagonal entries are sums of nonnegative event weights. A row's only
    possibly negative entry is its self-loop, after fixed-event cancellation.
    """
    if any(w < 0 for w in weights):
        raise ValueError('Event weights must be nonnegative.')
    stay = 1 - sum(weights)
    for x in range(n):
        if stay + sum(w for w, f in zip(weights, events) if f[x] == x) < 0:
            raise ValueError('The event weights do not give a stochastic row.')


def likelihood(events, initial, sites):
    """Sparse forward recurrence, including coincident/self-loop events."""
    state = list(initial)
    for weights, emissions in sites:
        nxt = [(1 - sum(weights)) * p for p in state]
        for w, f in zip(weights, events):
            for x, p in enumerate(state):
                nxt[f[x]] += w * p
        state = [p * e for p, e in zip(nxt, emissions)]
    return sum(state)


def solve(data):
    r = int(data['r'])
    if r < 0:
        raise ValueError('r must be nonnegative.')
    family = data['family']
    events = event_maps(r, family)
    n = 1 << r
    initial = [fraction(x) for x in data['initial']]
    if len(initial) != n or any(x < 0 for x in initial) or sum(initial) != 1:
        raise ValueError('initial must be a probability vector on the switching cube.')
    sites = []
    for site in data['sites']:
        w = [fraction(x) for x in site['weights']]
        e = [fraction(x) for x in site['emissions']]
        if len(w) != len(events) or len(e) != n:
            raise ValueError('Incorrect number of event weights or emission values.')
        if any(x < 0 for x in w) or any(not 0 <= x <= 1 for x in e):
            raise ValueError('Weights must be nonnegative and emissions lie in [0,1].')
        validate_weights(events, w, n)  # actual per-row bounds, not a global probe bound
        sites.append((w, e))
    signatures = [tuple(e[x] for _, e in sites) for x in range(n)]
    labels = compile_labels(r, family, signatures)
    cert = certify(events, labels, signatures)
    if not cert['ok']:
        raise AssertionError(cert)
    reps = cert['representatives']
    agg_initial = [F(0)] * len(reps)
    for x, c in enumerate(labels):
        agg_initial[c] += initial[x]
    agg_sites = [(w, [e[x] for x in reps]) for w, e in sites]
    score = likelihood(cert['events'], agg_initial, agg_sites)
    return {'family': family, 'states_before': n, 'states_after': len(reps),
            'labels': labels, 'certificate': cert,
            'likelihood': str(score),
            'scope': 'Exact for supplied emissions and the stated event family; '
                     'recheck emissions after changing network parameters.'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', nargs='?', help='JSON file; otherwise read standard input')
    args = parser.parse_args()
    with open(args.input) if args.input else sys.stdin as handle:
        data = json.load(handle)
    print(json.dumps(solve(data), indent=2))


if __name__ == '__main__':
    main()
