"""Exact checks for the weighted quartet recoding and its count representation."""

import json
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
from random import Random


SPLITS = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))


def transition(pi, retention, a, b):
    return retention * (a == b) + (1 - retention) * pi[b]


def direct(model, pattern, split):
    mass = F()
    u, v, w, x = (pattern[i] for i in split)
    for p, pi, r, z in model:
        for a, b in product(range(len(pi)), repeat=2):
            mass += (p * pi[a] * transition(pi, z, a, b)
                     * transition(pi, r, a, u) * transition(pi, r, a, v)
                     * transition(pi, r, b, w) * transition(pi, r, b, x))
    return mass


def factored_tables(model):
    result = []
    for p, pi, r, z in model:
        states = range(len(pi))
        tip = [[transition(pi, r, a, u) for u in states] for a in states]
        joint = [[(1 - r * r) * pi[u] * pi[v] + (u == v) * r * r * pi[u] for v in states]
                 for u in states]
        result.append((p, pi, tip, z, joint))
    return result


def profiles(tables, pattern):
    values = [F(), F(), F()]
    for p, pi, tip, z, joint in tables:
        star = sum(pi[a] * prod(tip[a][u] for u in pattern) for a in range(len(pi)))
        for idx, (i, j, k, l) in enumerate(SPLITS):
            values[idx] += p * (z * star + (1 - z) * joint[pattern[i]][pattern[j]]
                                * joint[pattern[k]][pattern[l]])
    return values


def fitch(pattern, split):
    a, b, c, d = (pattern[i] for i in split)
    return (a != b) + (c != d) + ({a, b}.isdisjoint({c, d}))


def brute_parsimony(pattern, split):
    a, b, c, d = (pattern[i] for i in split)
    return min((a != u) + (b != u) + (u != v) + (c != v) + (d != v)
               for u, v in product(set(pattern), repeat=2))


def shape(pattern):
    return tuple(sorted(Counter(pattern).values(), reverse=True))


def repeat_split(pattern):
    return next(s for s, (i, j, k, l) in enumerate(SPLITS)
                if pattern[i] == pattern[j] or pattern[k] == pattern[l])


def invariant_profile(tables, pattern):
    category = shape(pattern)
    values = profiles(tables, pattern)
    if category not in ((2, 2), (2, 1, 1)):
        return None, values[0], F(1), pattern
    favored = repeat_split(pattern)
    base = values[(favored + 1) % 3]
    code = pattern
    if category == (2, 1, 1):
        counts = Counter(pattern)
        code = tuple(int(counts[state] == 2) for state in pattern)
    return favored, base, values[favored] / base, code


def closed_form(model, k, multiplicity):
    total_low, total_gain = F(), F()
    for p, pi, r, z in model:
        a = (1 + (k - 1) * r) / k
        b = (1 - r) / k
        lower = (1 - r * r) / k ** 2
        gap = r * r / k
        if multiplicity == (2, 2):
            star = (2 * a * a * b * b + (k - 2) * b ** 4) / k
            gain = (1 - z) * gap * (2 * lower + gap)
        else:
            star = (a * a * b * b + 2 * a * b ** 3 + (k - 3) * b ** 4) / k
            gain = (1 - z) * gap * lower
        total_low += p * (z * star + (1 - z) * lower ** 2)
        total_gain += p * gain
    return total_low, 1 + total_gain / total_low


def uniform_model(k, mixed):
    pi = [F(1, k)] * k
    if mixed:
        return [(F(1, 5), pi, F(1, 7), F(7, 9)), (F(2, 5), pi, F(2, 3), F(1, 9)),
                (F(2, 5), pi, F(9, 10), F(3, 4))]
    return [(F(1), pi, F(1, 2), F(1, 2))]


def nonuniform_model(k):
    total = sum(range(1, k + 1))
    pi = [F(i + 1, total) for i in range(k)]
    return [(F(2, 3), pi, F(1, 3), F(4, 5)),
            (F(1, 3), list(reversed(pi)), F(3, 4), F(2, 7))]


def boundary_model(k):
    pi = [F(1, k)] * k
    return [(F(1, 3), pi, F(1), F(1)), (F(1, 6), pi, F(0), F(0)),
            (F(1, 2), pi, F(2, 5), F(4, 5))]


def run():
    pattern_checks = split_checks = alignments = 0
    rng = Random(322)
    for k in range(2, 6):
        for model in (uniform_model(k, False), uniform_model(k, True),
                      nonuniform_model(k), boundary_model(k)):
            tables = factored_tables(model)
            all_patterns = list(product(range(k), repeat=4))
            known = {}
            normalizers = [F(), F(), F()]
            for x in all_patterns:
                favored, baseline, weight_ratio, code = invariant_profile(tables, x)
                if favored is not None:
                    assert weight_ratio > 1
                if shape(x) == (2, 1, 1):
                    assert all(fitch(x, split) == 2 for split in SPLITS)
                known[x] = (favored, baseline, weight_ratio, code)
                for index, split in enumerate(SPLITS):
                    observed = direct(model, x, split)
                    assert fitch(x, split) == brute_parsimony(x, split)
                    assert fitch(code, split) == brute_parsimony(code, split)
                    assert observed > 0 and observed == baseline * weight_ratio ** (2 - fitch(code, split))
                    normalizers[index] += observed
                    split_checks += 1
                pattern_checks += 1
            assert normalizers == [1, 1, 1]
            is_uniform = all(len(set(pi)) == 1 for _, pi, _, _ in model)
            if is_uniform:
                low22, odds22 = closed_form(model, k, (2, 2))
                assert known[(0, 0, 1, 1)][1:3] == (low22, odds22)
                if k >= 3:
                    low211, odds211 = closed_form(model, k, (2, 1, 1))
                    assert known[(0, 0, 1, 2)][1:3] == (low211, odds211)
                    assert odds22 > odds211 > 1
            for _ in range(8):
                sample = rng.choices(all_patterns, k=18)
                counts = Counter((tuple(sorted(x)), known[x][0]) for x in sample)
                baseline = prod(known[x][1] for x in sample)
                representative = {tuple(sorted(x)): known[x][2] for x in sample}
                for idx in range(3):
                    compressed = baseline * prod(representative[category] ** count
                                                 for (category, favored), count in counts.items()
                                                 if favored == idx)
                    direct_product = prod(profiles(tables, x)[idx] for x in sample)
                    assert compressed == direct_product
                alignments += 1

    tables = factored_tables(uniform_model(4, False))
    profiles22 = profiles(tables, (0, 0, 1, 1))
    profiles211 = profiles(tables, (0, 1, 0, 2))
    assert profiles22 == [F(q, 4096) for q in (31, 11, 11)]
    assert profiles211 == [F(q, 4096) for q in (9, 15, 9)]
    scores = [a * b ** 3 for a, b in zip(profiles22, profiles211)]
    assert scores.index(max(scores)) == 1 and scores.count(max(scores)) == 1
    return {'pattern_model_cases': pattern_checks, 'exact_split_likelihood_checks': split_checks,
            'exact_counted_alignments': alignments, 'witness_22_likelihoods': [str(x) for x in profiles22],
            'witness_211_likelihoods': [str(x) for x in profiles211]}


if __name__ == '__main__':
    output = json.dumps(run(), indent=2, sort_keys=True) + '\n'
    saved = Path(__file__).with_name('results.json')
    if saved.exists():
        assert saved.read_text() == output
    print(output, end='')
