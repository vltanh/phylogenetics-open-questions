#!/usr/bin/env python3
"""Exact counts of displaying binary trees and their splits.

Input labels are 0 through n - 1. Each row [a,b,c,d] requests ab|cd.
A reported split lists its side not containing the anchor.
"""

import argparse
import json
from pathlib import Path


def transform(values, dimension, *, inverse=False, transpose=False):
    """Subset zeta/Möbius transform or its matrix transpose."""
    values = values.copy()
    for bit_index in range(dimension):
        bit = 1 << bit_index
        for low in range(0, len(values), 2 * bit):
            for offset in range(bit):
                outside, inside = low + offset, low + offset + bit
                target, source = (outside, inside) if transpose else (inside, outside)
                if inverse:
                    values[target] -= values[source]
                else:
                    values[target] += values[source]
    return values


def cut_violations(rows, labels, anchor):
    """Count the colours whose two edges cross each cut."""
    bit = {label: 1 << index for index, label in enumerate(labels)}
    bit[anchor] = 0
    coefficients = [0] * (1 << len(labels))
    for a, b, c, d in rows:
        for u, v in ((a, b), (b, a)):
            for x, y in ((c, d), (d, c)):
                if u == anchor or x == anchor:
                    continue
                inside = bit[u] | bit[x]
                coefficients[inside] += 1
                if v != anchor:
                    coefficients[inside | bit[v]] -= 1
                if y != anchor:
                    coefficients[inside | bit[y]] -= 1
                if v != anchor and y != anchor:
                    coefficients[inside | bit[v] | bit[y]] += 1
    return transform(coefficients, len(labels))


def ranked_counts(allowed, dimension):
    """Count ordered hierarchy encodings and differentiate all clade flags."""
    size = len(allowed)
    ranks = [mask.bit_count() for mask in range(size)]
    by_rank = [[] for _ in range(dimension + 1)]
    for mask, k in enumerate(ranks):
        by_rank[k].append(mask)

    counts = [0] * size
    joins = [0] * size
    zeta = [[0] * size for _ in range(dimension + 1)]
    for mask in by_rank[1]:
        counts[mask] = 1
    zeta[1] = transform(counts, dimension)
    for k in range(2, dimension + 1):
        product_layer = [
            sum(zeta[j][mask] * zeta[k - j][mask] for j in range(1, k))
            for mask in range(size)
        ]
        union_layer = transform(product_layer, dimension, inverse=True)
        values = [0] * size
        for mask in by_rank[k]:
            joins[mask] = union_layer[mask]
            counts[mask] = values[mask] = allowed[mask] * joins[mask]
        if k < dimension:
            zeta[k] = transform(values, dimension)

    adjoint_zeta = [[0] * size for _ in range(dimension + 1)]
    support = [0] * size
    scale = 1 << (dimension - 1)
    for k in range(dimension, 1, -1):
        adjoint_counts = transform(adjoint_zeta[k], dimension, transpose=True)
        if k == dimension:
            adjoint_counts[-1] += 1
        adjoint_join = [0] * size
        for mask in by_rank[k]:
            adjoint_join[mask] = allowed[mask] * adjoint_counts[mask]
            support[mask], remainder = divmod(adjoint_join[mask] * joins[mask], scale)
            assert remainder == 0
        adjoint_product = transform(adjoint_join, dimension, inverse=True, transpose=True)
        for j in range(1, k):
            # The sum contains both ordered child ranks. Differentiate both factors.
            left, right = k - j, j
            for mask, outer in enumerate(adjoint_product):
                adjoint_zeta[left][mask] += 2 * outer * zeta[right][mask]
    count, remainder = divmod(counts[-1], scale)
    assert remainder == 0
    return count, support, counts


def displaying_witness(counts, labels, mask):
    """Return a nested rooted hierarchy, with the anchor attached separately."""
    if mask.bit_count() == 1:
        return labels[mask.bit_length() - 1]
    part = (mask - 1) & mask
    while part:
        rest = mask ^ part
        if counts[part] > 0 and counts[rest] > 0:
            return [displaying_witness(counts, labels, part),
                    displaying_witness(counts, labels, rest)]
        part = (part - 1) & mask
    raise ValueError('No displaying subtree for this cluster')


def solve(n, quartets, anchor=None):
    """Compute exact split support, compatibility, definitiveness and identification."""
    if n < 4:
        raise ValueError('Use at least four taxon labels.')
    anchor = n - 1 if anchor is None else anchor
    if anchor not in range(n):
        raise ValueError('The anchor must be a taxon label.')
    rows = [tuple(row) for row in quartets]
    if any(len(row) != 4 or len(set(row)) != 4 or any(x not in range(n) for x in row)
           for row in rows):
        raise ValueError('Each quartet needs four distinct labels in 0 through n - 1.')
    normalized = set()
    for a, b, c, d in rows:
        left, right = sorted((tuple(sorted((a, b))), tuple(sorted((c, d)))))
        normalized.add(left + right)
    rows = normalized
    labels = [i for i in range(n) if i != anchor]
    dimension = len(labels)
    allowed = [int(v == 0) for v in cut_violations(rows, labels, anchor)]
    number, support, rooted_counts = ranked_counts(allowed, dimension)
    splits = {}
    for mask, count in enumerate(support):
        if count and 2 <= mask.bit_count() <= n - 2:
            side = tuple(label for index, label in enumerate(labels) if mask & (1 << index))
            splits[side] = count
    forced = [set(side) for side, count in splits.items() if count == number]
    identifies = bool(number) and all(
        any(((a in side and b in side and c not in side and d not in side)
             or (c in side and d in side and a not in side and b not in side)) for side in forced)
        for a, b, c, d in rows
    )
    witness = displaying_witness(rooted_counts, labels, (1 << dimension) - 1) if number else None
    return {'anchor': anchor, 'count': number, 'compatible': number > 0,
            'definitive': number == 1, 'identifies': identifies, 'witness': witness,
            'splits': [{'side': side, 'count': count, 'forced': count == number}
                       for side, count in splits.items()]}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('instance', type=Path, help='JSON file containing n, quartets and optional anchor')
    args = parser.parse_args()
    instance = json.loads(args.instance.read_text())
    print(json.dumps(solve(instance['n'], instance['quartets'], instance.get('anchor')), indent=2))
