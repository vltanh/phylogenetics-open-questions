"""Reference-relative split certificates using simultaneous correlation intervals."""

import argparse
import json
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import inf, isqrt, nextafter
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


def _log_unit_upper(x, terms=16):
    """Upper bound on log(x) for 1 <= x <= 2 by the atanh series."""
    z = (x - 1) / (x + 1)
    square = z*z
    value = F(0)
    power = z
    for j in range(terms):
        value += power / (2*j + 1)
        power *= square
    return 2 * (value + power / ((2*terms + 1) * (1-square)))


@lru_cache(maxsize=64)
def log_upper(x):
    if x < 1:
        raise ValueError('the logarithm argument must be at least one')
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < 2**k:
        k -= 1
    return k*_log_unit_upper(F(2)) + _log_unit_upper(x / F(2**k))


@lru_cache(maxsize=512)
def sample_radius(pairs, length, delta):
    """Round the upper bound on the sampling radius up on a grid that refines with sample size."""
    square = log_upper(F(2*pairs) / delta) / (2*length)
    scale = 2**64 * length
    numerator = square.numerator * scale**2
    lower = isqrt(numerator // square.denominator)
    rounded = lower + (lower**2 * square.denominator < numerator)
    return F(rounded, scale)


def pair_interval(estimate, reference, states, count, delta, center='estimate'):
    """Correlation endpoints, using a mismatch interval centered at the chosen alignment."""
    if not reference or (center == 'estimate' and not estimate):
        return None
    radius = sample_radius(count, len(reference), F(str(delta)))
    if center == 'estimate':
        shared = len(estimate.keys() & reference.keys())
        radius += 1 - F(shared, max(len(estimate), len(reference)))
        mismatch = F(sum(estimate.values()), len(estimate))
    elif center == 'reference':
        mismatch = F(sum(reference.values()), len(reference))
    else:
        raise ValueError('center must be estimate or reference')
    scale = F(states, states - 1)
    low = max(0, 1 - scale*(mismatch + radius))
    high = min(1, 1 - scale*(mismatch - radius))
    return None if low > high else (low, high)


def certifies(quartet, intervals):
    """One strict correlation-product comparison suffices on a tree metric."""
    a, b, c, d = quartet

    def pair(x, y):
        return intervals.get(tuple(sorted((x, y)))) or (0, 1)

    within = pair(a, b)[0] * pair(c, d)[0]
    return within > min(pair(a, c)[1]*pair(b, d)[1], pair(a, d)[1]*pair(b, c)[1])


def star_pairs(side):
    anchor, *remaining = sorted(side)
    return [(anchor, tip) for tip in remaining]


def connected(vertices, edges):
    components = {v: v for v in vertices}

    def root(v):
        while v != components[v]:
            components[v] = components[components[v]]
            v = components[v]
        return v

    for u, v in edges:
        components[root(u)] = root(v)
    return len({root(v) for v in vertices}) == 1


def covers_split(left, right, intervals, cover):
    """Check crossing witnesses by stars, linked spanning trees, or all cuts."""
    if cover == 'star':
        return all(certifies((*p, *q), intervals)
                   for p, q in product(star_pairs(left), star_pairs(right)))
    if cover not in ('trees', 'cuts'):
        raise ValueError('cover must be star, trees or cuts')
    if len(left) > len(right):
        left, right = right, left

    witness = {p: {q for q in combinations(sorted(right), 2) if certifies((*p, *q), intervals)}
               for p in combinations(sorted(left), 2)}
    if connected(left, (p for p, edges in witness.items() if connected(right, edges))):
        return True
    if cover == 'trees':
        return connected(right, (q for q in combinations(sorted(right), 2)
                                 if connected(left, (p for p, edges in witness.items() if q in edges))))

    anchor, *others = sorted(left)
    for r in range(len(others)):
        for part in combinations(others, r):
            cut = {anchor, *part}
            supported = set()
            for (x, y), edges in witness.items():
                if (x in cut) != (y in cut):
                    supported.update(edges)
            if not connected(right, supported):
                return False
    return True


def round_up(value):
    nearest = float(value)
    return nextafter(nearest, inf) if F(nearest) < value else nearest


def evaluate(estimate, reference, proposed_splits, states=4, delta=0.05,
             center='estimate', cover='star', look=None):
    delta = F(str(delta))
    if set(estimate) != set(reference) or len(reference) < 4:
        raise ValueError('alignments must share at least four taxa')
    if not isinstance(states, int) or states < 2 or not 0 < delta < 1:
        raise ValueError('states must be an integer of at least two and delta between zero and one')
    if look is not None:
        if not isinstance(look, int) or look < 1:
            raise ValueError('look must be a positive integer')
        delta /= look*(look+1)
    if center not in ('estimate', 'reference') or cover not in ('star', 'trees', 'cuts'):
        raise ValueError('unknown center or coverage test')
    for taxon in reference:
        if estimate[taxon].replace('-', '') != reference[taxon].replace('-', ''):
            raise ValueError(f'ungapped sequences differ for {taxon}')
    expressed = set(''.join(reference.values())) - {'-'}
    if len(expressed) > states:
        raise ValueError('reference uses more symbols than the stated alphabet size')
    observed = project(estimate)
    true_pairs = project(reference)
    intervals = {pair: pair_interval(observed[pair], matching, states, len(true_pairs), delta, center)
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
                    if covers_split(a, taxa - a, intervals, cover)}
    bound = 1 - F(len(certificates), len(taxa)-3)
    return {'certified_splits': sorted(certificates),
            'false_negative_upper_bound': round_up(bound),
            'false_negative_exact': str(bound),
            'delta': round_up(delta), 'delta_exact': str(delta), 'states': states,
            'center': center, 'cover': cover, 'look': look}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('dataset', type=Path, help='JSON with estimate, reference, and splits')
    parser.add_argument('--states', type=int, default=4)
    parser.add_argument('--delta', default='0.05', help='exact decimal or fraction in (0, 1)')
    parser.add_argument('--look', type=int, help='positive index for summable failure budgets')
    parser.add_argument('--center', choices=('estimate', 'reference'), default='estimate')
    parser.add_argument('--cover', choices=('star', 'trees', 'cuts'), default='star',
                        help='cuts enumerates bipartitions of the smaller side')
    arguments = parser.parse_args()
    data = json.loads(arguments.dataset.read_text())
    print(json.dumps(evaluate(data['estimate'], data['reference'], data['splits'],
                              arguments.states, arguments.delta, arguments.center,
                              arguments.cover, arguments.look), indent=2))


if __name__ == '__main__':
    main()
