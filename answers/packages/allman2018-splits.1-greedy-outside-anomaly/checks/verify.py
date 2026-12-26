#!/usr/bin/env python3
"""Exact six-taxon MSC counterexample, with two independent enumerations.

No simulation or floating-point inequality is used for a certificate.
Labels a,b,c,d,e,f have masks 1,2,4,8,16,32.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import comb, prod
from pathlib import Path
import argparse
import json

FULL = 63
SURVIVAL = (Q(1, 2), Q(24, 25), Q(4, 5), Q(19, 20))
MATCHING = (3, 7, 15)
GREEDY = (15, 3, 12)


def seq_probability(a, b, x):
    """One specified ordered pair sequence, including no further event."""
    rates = [comb(k, 2) for k in range(b, a + 1)]
    return sum((x ** r / prod(s - r for s in rates if s != r)
                for r in rates), Q(0))


def joins(lines):
    for i, j in combinations(range(len(lines)), 2):
        c = lines[i] | lines[j]
        yield c, tuple(sorted([c] + [v for k, v in enumerate(lines) if k not in (i, j)]))


def population(states, x):
    """First algorithm: propagate forest distributions by number of events."""
    output = Counter()
    for (lines, clades), start_weight in states.items():
        a = len(lines)
        level = Counter({(lines, clades): 1})
        for k in range(a):
            w = start_weight * seq_probability(a, a - k, x)
            assert w >= 0
            following = Counter()
            for (current, gene), count in level.items():
                output[current, gene] += w * count
                for c, after in joins(current):
                    following[after, gene | frozenset([c])] += count
            level = following
    assert sum(output.values()) == sum(states.values())
    return output


def root_population(states):
    """Iterate the uniform pair choice at the infinite root population."""
    finished = Counter()
    level = states
    while level:
        after = Counter()
        for (lines, gene), weight in level.items():
            if len(lines) == 1:
                finished[gene] += weight
            else:
                w = weight / comb(len(lines), 2)
                for c, new_lines in joins(lines):
                    after[new_lines, gene | frozenset([c])] += w
        level = after
    return finished


def unroot(clades):
    return tuple(sorted({min(c, FULL ^ c) for c in clades if 2 <= c.bit_count() <= 4}))


def distribution(xs=SURVIVAL):
    states = Counter({((16, 32), frozenset()): Q(1)})
    for x, next_leaf in zip(xs, (8, 4, 2, 1)):
        states = population(states, x)
        states = Counter({(tuple(sorted(lines + (next_leaf,))), gene): weight
                          for (lines, gene), weight in states.items()})
    rooted = root_population(states)
    result = Counter()
    for g, p in rooted.items():
        result[unroot(g)] += p
    assert len(rooted) == 945 and len(result) == 105
    assert sum(result.values()) == 1 and min(result.values()) > 0
    return result


@cache
def topologies(leaves):
    """Independent enumeration of every rooted binary leaf-labelled tree."""
    if leaves.bit_count() == 1:
        return (frozenset(),)
    result = []
    left = (leaves - 1) & leaves
    while left:
        right = leaves ^ left
        if left < right:
            result.extend(a | b | frozenset([leaves])
                          for a in topologies(left) for b in topologies(right))
        left = (left - 1) & leaves
    return tuple(result)


def history_distribution(xs=SURVIVAL):
    """Second algorithm: target-filtered history counting, then integrate."""
    output = Counter()
    for target in topologies(FULL):
        @cache
        def target_paths(lines, k):
            if k == 0:
                return Counter({lines: 1})
            counts = Counter()
            for c, after in joins(lines):
                if c in target:
                    for final, count in target_paths(after, k - 1).items():
                        counts[final] += count
            return counts
        states = Counter({(16, 32): Q(1)})
        for x, next_leaf in zip(xs, (8, 4, 2, 1)):
            following = Counter()
            for lines, mass in states.items():
                a = len(lines)
                for k in range(a):
                    w = mass * seq_probability(a, a - k, x)
                    for final, count in target_paths(lines, k).items():
                        following[tuple(sorted(final + (next_leaf,)))] += w * count
            states = following
        prob = Q(0)
        for lines, mass in states.items():
            count = sum(target_paths(lines, len(lines) - 1).values())
            prob += mass * count / prod(comb(k, 2) for k in range(2, len(lines) + 1))
        output[unroot(target)] += prob
    return output


def compatible(a, b):
    return any(x == 0 for x in (a & b, a & (FULL ^ b), (FULL ^ a) & b,
                               (FULL ^ a) & (FULL ^ b)))


def split_distribution(p):
    result = Counter()
    for t, mass in p.items():
        for s in t:
            result[s] += mass
    return result


def certificate(p):
    splits = split_distribution(p)
    assert set(p) == {unroot(t) for t in topologies(FULL)}
    modal_gap = min(p[MATCHING] - mass for t, mass in p.items() if t != MATCHING)
    assert modal_gap > Q(1, 250)
    chosen = []
    margins = []
    for s in sorted(splits, key=lambda s: (-splits[s], s)):
        if all(compatible(s, t) for t in chosen):
            rivals = [splits[t] for t in splits if t != s and t not in chosen
                      and all(compatible(t, a) for a in chosen)]
            if rivals:
                margins.append(splits[s] - max(rivals))
            chosen.append(s)
    assert tuple(chosen) == GREEDY and set(chosen) != set(MATCHING)
    assert min(margins) > Q(1, 250)
    assert max(splits.values()) < Q(61, 100)
    assert min(splits[s] for s in GREEDY) > Q(1, 5)
    return {
        'model': 'one-lineage-per-species Kingman MSC; unrooted unranked observations',
        'taxa': list('abcdef'),
        'species_tree': '(a,(b,(c,(d,(e,f)))))',
        'population_masks': [48, 56, 60, 62],
        'survival_probabilities': [str(x) for x in SURVIVAL],
        'matching_splits': list(MATCHING),
        'greedy_splits_in_order': chosen,
        'probabilities': [{'splits': list(t), 'p': str(p[t])} for t in sorted(p)],
        'split_probabilities': {str(s): str(splits[s]) for s in sorted(splits)},
        'modal_gap': str(modal_gap),
        'greedy_gaps': [str(g) for g in margins],
        'uniform_gap_lower_bound': '1/250',
        'coordinate_perturbation_radius': '1/1000',
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true', help='refresh the checked JSON certificate')
    args = parser.parse_args()
    p = distribution()
    independent = history_distribution()
    assert p == independent, 'Independent MSC implementations disagree'
    c = certificate(p)
    path = Path(__file__).with_name('certificate.json')
    if args.write:
        path.write_text(json.dumps(c, indent=2) + '\n')
    else:
        assert json.loads(path.read_text()) == c
    # Published five-taxon split result: add f above the five-taxon ingroup.
    # Exact uniform-root limits: all-zero finite lengths reproduce the Kingman law.
    star = distribution((Q(1),) * 4)
    assert sum(star.values()) == 1
    assert star == history_distribution((Q(1),) * 4)
    print('PASS: two exact MSC algorithms agree on all 105 unrooted topologies.')
    print('PASS: matching topology uniquely modal; minimum gap =', c['modal_gap'])
    print('PASS: strict greedy order ef, ab, cd; all decision gaps > 1/250.')
    print('PASS: zero-length limit and catalogue/table completeness.')


if __name__ == '__main__':
    main()
