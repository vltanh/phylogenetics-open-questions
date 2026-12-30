#!/usr/bin/env python3
"""Consensus of compressed 1-nested networks represented by set pairs.

Use integer or string taxa and encode a pair as [S, H] with lists S and H.
Quotas, weights and edit prices are exact rationals. The output encodes
networks via the correspondence of Huber, Moulton and Spillner.
"""

import argparse
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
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


def subsets(items):
    items = tuple(items)
    for size in range(len(items) + 1):
        yield from map(frozenset, combinations(items, size))


def admissible(voters, ordinary, reticulate):
    """Test the coalition characterization on finite families of frozensets."""
    voters = frozenset(voters)
    if (not voters or voters not in reticulate or
            any(a - voters for a in ordinary | reticulate)):
        return False
    if any(not (a & b) for a, b in combinations_with_replacement(ordinary, 2)):
        return False
    if any(not (a & b & c) for a, b, c in combinations_with_replacement(reticulate, 3)):
        return False
    return all((a | extra) in ordinary for a in reticulate for extra in subsets(voters - a))


def aggregate(profiles, ordinary, reticulate):
    """Apply families excluding the empty set. Ballot indices name the voters."""
    if not profiles or frozenset() in ordinary | reticulate:
        raise ValueError('Supply ballots and exclude the empty coalition.')
    voters = {}
    for index, ballot in enumerate(profiles):
        for a in ballot:
            voters.setdefault(a, set()).add(index)
    return {a for a, v in voters.items() if frozenset(v) in (reticulate if a[1] else ordinary)}


def quotas(p, q):
    p, q = Fraction(p), Fraction(q)
    if not (0 <= p < 1 and 0 <= q < 1):
        raise ValueError('Quotas must be in [0,1).')
    return p, q


def fixed_size(m, p, q):
    """Test uniform compatibility over arbitrary taxa for an electorate of size m."""
    if type(m) is not int or m < 1:
        raise ValueError('Supply a positive integer electorate size.')
    p, q = quotas(p, q)
    s, t = int(m * p) + 1, int(m * q) + 1
    return m < 2 * s and 2 * m < 3 * t and s <= t


def select(profiles, weights, p, q):
    """Accumulate votes for observed pairs in a single pass."""
    weights = [Fraction(x) for x in weights]
    p, q = quotas(p, q)
    if len(profiles) != len(weights) or not profiles:
        raise ValueError('Supply one weight per input profile, with at least one profile.')
    if any(w < 0 for w in weights) or sum(weights) != 1:
        raise ValueError('Weights must be nonnegative and sum to one.')
    support = {}
    for ballot, w in zip(profiles, weights):
        for a in set(ballot):
            support[a] = support.get(a, Fraction(0)) + w
    return {a for a, mass in support.items() if mass > (q if a[1] else p)}, support


def complete(system):
    return system | {pair(h) for s, h in system if h}


def prune(system):
    return {a for a in system if not a[1] or pair(a[1]) in system}


def mixed(system, add, drop):
    """Minimize nonnegative edit prices when complete and prune are compatible.

    Each price function maps one pair to a rational. A tie adds the stem.
    """
    groups = {}
    for a in system:
        if a[1] and pair(a[1]) not in system:
            groups.setdefault(pair(a[1]), set()).add(a)
    output, total = set(system), Fraction(0)
    for stem, group in groups.items():
        charge = Fraction(add(stem))
        prices = [Fraction(drop(a)) for a in group]
        if charge < 0 or any(price < 0 for price in prices):
            raise ValueError('Negative edit price.')
        penalty = sum(prices)
        if charge <= penalty:
            output.add(stem)
        else:
            output -= group
        total += min(charge, penalty)
    return output, total


def encode(system):
    return sorted([[sorted(s), sorted(h)] for s, h in system])


def evaluate(data, add_cost=1, drop_cost=1):
    taxa = data['taxa']
    if (not isinstance(taxa, list) or not taxa or type(taxa[0]) not in (str, int) or
            any(type(x) is not type(taxa[0]) for x in taxa) or len(taxa) != len(set(taxa))):
        raise ValueError('Use a nonempty list of distinct strings or distinct integer taxa.')
    add_cost, drop_cost = Fraction(add_cost), Fraction(drop_cost)
    if min(add_cost, drop_cost) < 0:
        raise ValueError('Edit prices must be nonnegative.')
    profiles = []
    for row in data['profiles']:
        ballot = set()
        for s, h in row:
            if (not isinstance(s, list) or not isinstance(h, list) or
                    any(type(x) is not type(taxa[0]) for x in s + h)):
                raise ValueError('Pair components must be lists of taxon labels.')
            ballot.add(pair(s, h))
        if not compatible(taxa, ballot):
            raise ValueError('An input is not a compatible set-pair encoding.')
        profiles.append(ballot)
    if not profiles:
        raise ValueError('Supply ballots.')
    m = len(profiles)
    weights = data.get('weights', [Fraction(1, m)] * m)
    p, q = quotas(data.get('p', '1/2'), data.get('q', '2/3'))
    raw, support = select(profiles, weights, p, q)
    added, deleted = complete(raw), prune(raw)
    guaranteed = p >= Fraction(1, 2) and q >= Fraction(2, 3)
    repairable = compatible(taxa, added) and compatible(taxa, deleted)
    output = {'raw': encode(raw), 'raw_compatible': compatible(taxa, raw),
              'addition_repair': encode(added), 'deletion_repair': encode(deleted),
              'repair_theorem_applies': guaranteed, 'repairable': repairable,
              'raw_universally_valid': guaranteed and p <= q,
              'uniform_fixed_size_valid': fixed_size(m, p, q),
              'support': [{'pair': encode({a})[0], 'weight': str(support[a])}
                          for a in sorted(support, key=lambda a: encode({a}))]}
    if repairable:
        result, price = mixed(raw, lambda _: add_cost, lambda _: drop_cost)
        output.update(optimal_repair=encode(result), minimum_cost=str(price))
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', help='JSON input filename')
    parser.add_argument('--add-cost', default='1', help='price per added pair')
    parser.add_argument('--drop-cost', default='1', help='price per deleted pair')
    args = parser.parse_args()
    try:
        with open(args.input) as f:
            data = json.load(f, parse_float=Fraction)
        output = evaluate(data, args.add_cost, args.drop_cost)
    except (KeyError, ValueError, TypeError, IndexError, ZeroDivisionError, OSError) as exc:
        parser.error(str(exc))
    print(json.dumps(output, indent=2))


if __name__ == '__main__':
    main()
