"""Split-certificate diagnostic for a reference and estimated gapped alignment."""

import argparse
import json
from itertools import combinations, product
from math import log, sqrt
from pathlib import Path


def project(rows):
    if len({len(row) for row in rows.values()}) != 1:
        raise ValueError('rows of each alignment must share a column count')
    offsets = dict.fromkeys(rows, 0)
    matchings = {pair: {} for pair in combinations(sorted(rows), 2)}
    for column in zip(*(rows[key] for key in rows)):
        present = []
        for key, symbol in zip(rows, column):
            if symbol != '-':
                present.append((key, offsets[key], symbol))
                offsets[key] += 1
        for (a, i, x), (b, j, y) in combinations(sorted(present), 2):
            matchings[a, b][i, j] = x != y
    return matchings


def pair_interval(estimate, reference, states, count, delta):
    """Interval for the true equal-input correlation, in ascending order."""
    if not estimate or not reference:
        return None
    disagreement = 1 - len(estimate.keys() & reference.keys()) / max(len(estimate), len(reference))
    radius = disagreement + sqrt(log(2 * count / delta) / (2 * len(reference)))
    mismatch = sum(estimate.values()) / len(estimate)
    p_lower = max(0, mismatch - radius)
    p_upper = min((states - 1) / states, mismatch + radius)
    if p_lower > p_upper:
        return None
    scale = states / (states - 1)
    return max(0, 1 - scale * p_upper), min(1, 1 - scale * p_lower)


def certifies(quartet, intervals):
    a, b, c, d = quartet

    def pair(x, y):
        return intervals[tuple(sorted((x, y)))]

    def product_bounds(x, y, z, w):
        first, second = pair(x, y), pair(z, w)
        if first is None or second is None:
            return None
        return first[0] * second[0], first[1] * second[1]

    target = product_bounds(a, b, c, d)
    alternative = product_bounds(a, c, b, d)
    other = product_bounds(a, d, b, c)
    return (target is not None and alternative is not None and other is not None
            and target[0] > max(alternative[1], other[1]))


def star_pairs(side):
    anchor, *remaining = sorted(side)
    return [(anchor, tip) for tip in remaining]


def evaluate(estimate, reference, proposed_splits, states=4, delta=0.05):
    if set(estimate) != set(reference) or len(reference) < 4:
        raise ValueError('alignments must share at least four taxa')
    if states < 2 or not 0 < delta < 1:
        raise ValueError('states must be at least two and delta between zero and one')
    for taxon in reference:
        if estimate[taxon].replace('-', '') != reference[taxon].replace('-', ''):
            raise ValueError(f'ungapped sequences differ for {taxon}')
    expressed = set(''.join(reference.values())) - {'-'}
    if len(expressed) > states:
        raise ValueError('reference uses more symbols than the stated alphabet size')
    observed = project(estimate)
    true_pairs = project(reference)
    intervals = {pair: pair_interval(observed[pair], matching, states, len(true_pairs), delta)
                 for pair, matching in true_pairs.items()}
    taxa = set(reference)
    normalized = set()
    for proposed in proposed_splits:
        a = set(proposed)
        b = taxa - a
        if not a <= taxa or min(len(a), len(b)) < 2:
            raise ValueError('each proposed split must partition the taxa nontrivially')
        normalized.add(frozenset(a if min(taxa) in a else b))
    if len(normalized) > len(taxa) - 3 or any(
            not (a <= b or b <= a or a | b == taxa) for a, b in combinations(normalized, 2)):
        raise ValueError('the split list must be compatible')
    certificates = {tuple(sorted(a)) for a in normalized
                    if all(certifies((*p, *q), intervals)
                           for p, q in product(star_pairs(a), star_pairs(taxa - a)))}
    return {'certified_splits': sorted(certificates),
            'false_negative_upper_bound': 1 - len(certificates) / (len(taxa) - 3),
            'delta': delta, 'states': states}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('dataset', type=Path, help='JSON with estimate, reference, and splits')
    parser.add_argument('--states', type=int, default=4)
    parser.add_argument('--delta', type=float, default=0.05)
    arguments = parser.parse_args()
    data = json.loads(arguments.dataset.read_text())
    print(json.dumps(evaluate(data['estimate'], data['reference'], data['splits'],
                              arguments.states, arguments.delta), indent=2))


if __name__ == '__main__':
    main()
