#!/usr/bin/env python3
"""Exact, standard-library reproduction of both compatibility separations.

This is a supplementary computation. Lean checks independent finite Bellman tables,
attaining paths and the rational certificate, rather than trusting this Python code.
"""
from itertools import combinations, product
from fractions import Fraction
import json

SEQUENCES = ('AB', 'ABA', 'B', 'BAB', 'BAA')
EDGES = list(combinations(range(5), 2))
TRIPLES = list(combinations(range(5), 3))
EXPECTED_PAIRS = [1, 1, 1, 2, 2, 2, 2, 2, 2, 1]
EXPECTED_TRIPLES = [4, 4, 6, 4, 6, 4, 6, 6, 5, 5]
PLAIN = [1, 1, 1, 3, 2, 2, 2, 2, 2, 1]
ATTAINING = ('-AB-', '-ABA', '--B-', 'BAB-', 'BAA-')


def alignment_cost(rows):
    assert len({len(r) for r in rows}) <= 1
    return sum(a != b for i, j in combinations(range(len(rows)), 2)
               for a, b in zip(rows[i], rows[j]))


def exact_dp(strings):
    k = len(strings)
    lengths = tuple(map(len, strings))
    masks = [m for m in product((False, True), repeat=k) if any(m)]
    dp = {(0,) * k: 0}
    for s in product(*(range(n + 1) for n in lengths)):
        if not any(s):
            continue
        best = None
        for m in masks:
            if any(m[i] and s[i] == 0 for i in range(k)):
                continue
            prev = tuple(s[i] - m[i] for i in range(k))
            column = [strings[i][s[i] - 1] if m[i] else '-' for i in range(k)]
            score = sum(column[i] != column[j] for i, j in combinations(range(k), 2))
            score += dp[prev]
            best = score if best is None else min(best, score)
        dp[s] = best
    return dp[lengths]


def hypermetric_example():
    strings = ('AB', 'BB', 'BA', 'B', 'A')
    pairs = [exact_dp(tuple(strings[i] for i in p)) for p in EDGES]
    triples = [exact_dp(tuple(strings[i] for i in p)) for p in TRIPLES]
    assert pairs == [1, 2, 1, 1, 1, 1, 2, 1, 1, 1]
    assert triples == [4, 3, 4, 4, 4, 4, 3, 4, 4, 4]
    metric = [1, 2, 1, 1, 1, 1, 2, 1, 1, 2]
    hyper = [Fraction(x, 3) for x in [3, 6, 4, 3, 3, 3, 6, 4, 3, 5]]
    for vector in [metric, hyper]:
        x = dict(zip(EDGES, vector))
        assert all(x[e] >= b for e, b in zip(EDGES, pairs))
        assert all(sum(x[e] for e in combinations(p, 2)) >= b
                   for p, b in zip(TRIPLES, triples))
        def distance(i, j):
            return 0 if i == j else x[tuple(sorted((i, j)))]
        assert all(distance(i, k) <= distance(i, j) + distance(j, k)
                   for i, j, k in product(range(5), repeat=3))
    assert sum(metric) == 13 and sum(hyper) == Fraction(40, 3)
    excluded = set(combinations((0, 3, 4), 2))
    assert triples[5] + sum(b for e, b in zip(EDGES, pairs) if e not in excluded) == 13

    # Integer coefficients certify 3 * objective >= 40.
    coefficients = {e: 0 for e in EDGES}
    bound = 0
    for e, weight in [((0, 1), 2), ((0, 2), 4), ((1, 2), 2),
                      ((1, 3), 4), ((1, 4), 4)]:
        coefficients[e] += weight
        bound += weight * pairs[EDGES.index(e)]
    for p in [(0, 3, 4), (2, 3, 4)]:
        bound += 2 * triples[TRIPLES.index(p)]
        for e in combinations(p, 2):
            coefficients[e] += 2
    weights = [-1, 1, -1, 1, 1]
    assert sum(weights) == 1
    for i, j in EDGES:
        coefficients[(i, j)] -= weights[i] * weights[j]
    assert bound == 40 and all(v == 3 for v in coefficients.values())

    # A finite cut decomposition certifies the point against the full family.
    cuts = [3, 6, 8, 11, 11, 14, 14]
    for e, value in zip(EDGES, hyper):
        i, j = e
        assert sum(((mask >> i) & 1) != ((mask >> j) & 1) for mask in cuts) == 3 * value
    attaining = ('AB', 'BB', 'BA', 'B-', 'A-')
    assert [r.replace('-', '') for r in attaining] == list(strings)
    assert alignment_cost(attaining) == exact_dp(strings) == 14
    return {'strings': strings, 'pair_optima': pairs, 'triple_optima': triples,
            'projection_bound': 13, 'metric_bound': 13,
            'full_hypermetric_bound': '40/3', 'rounded_bound': 14,
            'global_optimum': 14, 'attaining_alignment': attaining,
            'cut_masks_for_three_times_primal': cuts, 'exact_certificate': True}


def main():
    pairs = [exact_dp(tuple(SEQUENCES[i] for i in p)) for p in EDGES]
    triples = [exact_dp(tuple(SEQUENCES[i] for i in p)) for p in TRIPLES]
    assert pairs == EXPECTED_PAIRS and triples == EXPECTED_TRIPLES
    x = dict(zip(EDGES, map(Fraction, PLAIN)))
    assert all(x[e] >= b for e, b in zip(EDGES, pairs))
    assert all(sum(x[e] for e in combinations(p, 2)) >= b for p, b in zip(TRIPLES, triples))
    assert sum(x.values()) == 17
    # The 014 triple plus all pairs outside it certify the plain optimum 17.
    excluded = set(combinations((0, 1, 4), 2))
    assert triples[2] + sum(b for e, b in zip(EDGES, pairs) if e not in excluded) == 17
    # Add triple 014, triple 024, pairs 12,13,23, then the triangle 04<=03+34.
    coefficients = {e: 0 for e in EDGES}
    for p in [(0, 1, 4), (0, 2, 4)]:
        for e in combinations(p, 2):
            coefficients[e] += 1
    for e in [(1, 2), (1, 3), (2, 3)]:
        coefficients[e] += 1
    coefficients[(0, 3)] += 1
    coefficients[(3, 4)] += 1
    coefficients[(0, 4)] -= 1
    assert all(v == 1 for v in coefficients.values())
    assert 6 + 6 + 2 + 2 + 2 == 18
    assert [r.replace('-', '') for r in ATTAINING] == list(SEQUENCES)
    assert alignment_cost(ATTAINING) == exact_dp(SEQUENCES) == 18
    metric_result = {'strings': SEQUENCES, 'pair_optima': pairs, 'triple_optima': triples,
                      'projection_bound': 17, 'metric_bound': 18, 'global_optimum': 18,
                      'attaining_alignment': ATTAINING, 'exact_certificate': True}
    print(json.dumps({'metric_example': metric_result,
                      'hypermetric_example': hypermetric_example()}, indent=2))


if __name__ == '__main__':
    main()
