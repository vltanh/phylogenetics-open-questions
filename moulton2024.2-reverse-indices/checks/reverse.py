#!/usr/bin/env python3
"""Exact reverse construction for coefficient matrices of diversity indices."""
from fractions import Fraction as Q
import argparse
import json


def mass(side, row):
    return sum((row[x] for x in side), Q(0))


def uniform(n, side):
    side = frozenset(side)
    if not side:
        raise ValueError('A cluster must be nonempty.')
    return tuple(Q(1, len(side)) if x in side else Q(0) for x in range(n))


def reverse_row(side, row):
    side = frozenset(side)
    p = mass(side, row)
    if not side:
        raise ValueError('A cluster must be nonempty.')
    if not p:
        return uniform(len(row), side)
    return tuple(row[x] / p if x in side else Q(0) for x in range(len(row)))


def affine_row(side, row):
    side = frozenset(side)
    p = mass(side, row)
    if not side:
        raise ValueError('A cluster must be nonempty.')
    return tuple(2 * row[x] + (1 - 2 * p) / len(side) if x in side else Q(0)
                 for x in range(len(row)))


def disintegrate(side, row):
    row = tuple(Q(x) for x in row)
    if sum(row) != 1:
        raise ValueError('Every supplied split row must sum to one.')
    side = frozenset(side)
    whole = frozenset(range(len(row)))
    other = whole - side
    if not side or not other or not side <= whole:
        raise ValueError('A split must have two nonempty sides on the taxon set.')
    p = mass(side, row)
    h, k = reverse_row(side, row), reverse_row(other, row)
    recovered = tuple(p * a + (1-p) * b for a, b in zip(h, k))
    return dict(mass=p, left=h, right=k, exact=(recovered == row),
                half_lift=(p == Q(1, 2)),
                left_free=(p == 0 and all(row[x] == 0 for x in side)),
                right_free=(p == 1 and all(row[x] == 0 for x in other)))


def canonical_split(side, n):
    side = frozenset(side)
    whole = frozenset(range(n))
    if not side or side == whole or not side <= whole:
        raise ValueError('A split must be proper.')
    return min(tuple(sorted(side)), tuple(sorted(whole - side)))


def reverse_index(data):
    taxa = data['taxa']
    if not taxa or len(taxa) != len(set(taxa)):
        raise ValueError('Taxa must be distinct and nonempty.')
    n = len(taxa)
    lookup = {x:i for i,x in enumerate(taxa)}
    def indices(names):
        if len(names) != len(set(names)):
            raise ValueError('Repeated taxon in a side or cluster.')
        return frozenset(lookup[x] for x in names)
    rows = {}
    for item in data['split_rows']:
        key = canonical_split(indices(item['side']), n)
        if key in rows:
            raise ValueError('Duplicate split, including its complementary presentation.')
        row = tuple(Q(x) for x in item['coefficients'])
        if len(row) != n or sum(row) != 1:
            raise ValueError('A split row must have one coefficient per taxon and sum to one.')
        rows[key] = row
    output, seen = [], set()
    for names in data['clusters']:
        side = indices(names)
        if not side or side in seen:
            raise ValueError('Clusters must be distinct and nonempty.')
        seen.add(side)
        if len(side) == n:
            output.append(dict(cluster=names, coefficients=uniform(n, side), full_cluster=True))
        else:
            row = rows[canonical_split(side, n)]
            result = disintegrate(side, row)
            output.append(dict(cluster=names, coefficients=result['left'], side_mass=result['mass'],
                               exact_disintegration=result['exact'], half_lift=result['half_lift'],
                               zero_side_fiber=result['left_free']))
    return dict(taxa=taxa, cluster_rows=output)


def encode(x):
    if isinstance(x, Q):
        return str(x)
    raise TypeError(type(x).__name__)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', help='JSON file containing taxa, clusters and split_rows')
    args = parser.parse_args()
    with open(args.input) as stream:
        result = reverse_index(json.load(stream))
    print(json.dumps(result, default=encode, indent=2))


if __name__ == '__main__':
    main()
