#!/usr/bin/env python3
"""Exact rational quota consensus and its two canonical repairs.

Input JSON: taxa, profiles (lists of [S,H]), optional rational-string weights,
and rational-string p,q. Output is a set-pair encoding; use the published
Huber--Moulton--Spillner decoder to obtain a compressed network.
"""
from fractions import Fraction
import argparse
import json


def pair(s, h=()):
    return frozenset(s), frozenset(h)


def below(a, b):
    s, h = a
    t, k = b
    return a != b and (s | h <= t or s | h <= k or (s < t and h == k and bool(h)))


def pair_ok(a, b):
    s, h = a
    t, k = b
    return sum((below(a, b), below(b, a), not ((s | h) & (t | k)),
                not (s & t) and h == k and bool(h))) == 1


def forbidden(a, b, c):
    s, h = a
    t, k = b
    u, l = c
    return h == k == l and bool(h) and not (s & t) and (s | t <= u or not ((s | t) & u))


def compatible(taxa, system):
    taxa = frozenset(taxa)
    if pair(taxa) not in system or any(pair([x]) not in system for x in taxa):
        return False
    for a in system:
        s, h = a
        if not s or s & h or not (s | h <= taxa):
            return False
        if h and pair(h) not in system:
            return False
    if any(not pair_ok(a, b) for a in system for b in system if a != b):
        return False
    return not any(forbidden(a, b, c) for a in system for b in system for c in system)


def select(profiles, weights, p, q):
    """One pass over observed encodings; all arithmetic is rational."""
    weights = [Fraction(x) for x in weights]
    p, q = Fraction(p), Fraction(q)
    if len(profiles) != len(weights) or not profiles:
        raise ValueError('Supply one weight per input profile, with at least one profile.')
    if any(w < 0 for w in weights) or sum(weights) != 1:
        raise ValueError('Weights must be nonnegative and sum to one.')
    if not (0 <= p < 1 and 0 <= q < 1):
        raise ValueError('Quotas must be in [0,1).')
    support = {}
    for ballot, w in zip(profiles, weights):
        for a in set(ballot):
            support[a] = support.get(a, Fraction(0)) + w
    return {a for a, mass in support.items() if mass > (q if a[1] else p)}, support


def complete(system):
    return system | {pair(h) for s, h in system if h}


def prune(system):
    return {a for a in system if not a[1] or pair(a[1]) in system}


def encode(system):
    return sorted([[sorted(s), sorted(h)] for s, h in system])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', help='JSON input filename')
    args = parser.parse_args()
    with open(args.input) as f:
        data = json.load(f)
    taxa = data['taxa']
    if not taxa or len(set(taxa)) != len(taxa):
        parser.error('Taxa must be nonempty and distinct.')
    profiles = [{pair(s, h) for s, h in row} for row in data['profiles']]
    if not profiles:
        parser.error('Supply at least one input profile.')
    if not all(compatible(taxa, row) for row in profiles):
        raise ValueError('An input is not a compatible set-pair encoding.')
    weights = data.get('weights', [str(Fraction(1, len(profiles)))] * len(profiles))
    p, q = Fraction(data.get('p', '1/2')), Fraction(data.get('q', '2/3'))
    raw, support = select(profiles, weights, p, q)
    added, deleted = complete(raw), prune(raw)
    guaranteed = p >= Fraction(1, 2) and q >= Fraction(2, 3)
    output = {'raw': encode(raw), 'raw_compatible': compatible(taxa, raw),
              'addition_repair': encode(added), 'deletion_repair': encode(deleted),
              'repair_theorem_applies': guaranteed,
              'raw_universally_valid': guaranteed and p <= q,
              'support': [{'pair': encode({a})[0], 'weight': str(support[a])}
                          for a in sorted(support, key=lambda a: encode({a}))]}
    if guaranteed:
        assert compatible(taxa, added) and compatible(taxa, deleted)
    print(json.dumps(output, indent=2))


if __name__ == '__main__':
    main()
