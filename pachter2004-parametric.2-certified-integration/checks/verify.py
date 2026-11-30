#!/usr/bin/env python3
"""Exact independent checks of the reduction, never a substitute for Lean elaboration."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial, prod
from pathlib import Path
import json
import random


def slot_indices(n, edge):
    return tuple(range(n)) if edge is None else tuple(edge[0] if k == edge[1] else k for k in range(n))


def likelihood(p, edge, y):
    return prod(p[k] if bit else 1 - p[k] for k, bit in zip(slot_indices(len(p), edge), y))


def all_success_score(p, edge):
    return prod(p[k] for k in slot_indices(len(p), edge))


def exponent(n, edge):
    return tuple(slot_indices(n, edge).count(k) for k in range(n))


def selected(p, edges):
    baseline = all_success_score(p, None)
    return all(all_success_score(p, e) <= baseline for e in edges)


def order_event(p, edges):
    return all(p[i] <= p[j] for i, j in edges)


def count_ideals(n, edges):
    """Classical subset DP, independent of permutation enumeration and model scoring."""
    predecessors = [0] * n
    for i, j in edges:
        predecessors[j] |= 1 << i

    @lru_cache(None)
    def visit(mask):
        if mask == (1 << n) - 1:
            return 1
        return sum(visit(mask | (1 << i)) for i in range(n)
                   if not mask & (1 << i) and not predecessors[i] & ~mask)

    return visit(0)


def check_presentation(n, edges, counters):
    edges = tuple(edges)
    for edge in (None,) + edges:
        exp = exponent(n, edge)
        assert sum(exp) == n and all(0 <= a <= 2 for a in exp)
    model_count = 0
    order_count = 0
    for p in permutations(range(1, n + 1)):
        # These are exact integer numerators of parameters p_i/(n+1).
        # Every likelihood has common degree n, so division by (n+1)^n cancels.
        model = selected(p, edges)
        order = order_event(p, edges)
        assert model == order
        model_count += model
        order_count += order
        counters['rank_model_checks'] += 1
    dynamic_count = count_ideals(n, edges)
    assert model_count == order_count == dynamic_count
    mass = Q(model_count, factorial(n))
    assert factorial(n) * mass == dynamic_count
    counters['presentations'] += 1


def check_normalized_model(n, edges, p, counters):
    explanations = (None,) + tuple(edges)
    prior = Q(1, len(explanations))
    total = Q(0)
    for edge in explanations:
        conditional_total = Q(0)
        for y in product((False, True), repeat=n):
            value = likelihood(p, edge, y)
            assert value >= 0
            conditional_total += value
            total += prior * value
            counters['joint_entries'] += 1
        assert conditional_total == 1
        score = all_success_score(p, edge)
        assert score == prod(t ** a for t, a in zip(p, exponent(n, edge)))
    assert total == 1
    scores = [prior * all_success_score(p, edge) for edge in explanations]
    evidence = sum(scores)
    posteriors = [score / evidence for score in scores]
    assert evidence > 0 and sum(posteriors) == 1 and all(x > 0 for x in posteriors)
    assert all(x <= posteriors[0] for x in posteriors) == order_event(p, edges)
    counters['normalized_models'] += 1


def main():
    counters = {'presentations': 0, 'rank_model_checks': 0,
                'normalized_models': 0, 'joint_entries': 0}
    rng = random.Random(2004)
    for n in range(6):
        possible = tuple(combinations(range(n), 2))
        for mask in range(1 << len(possible)):
            edges = tuple(e for k, e in enumerate(possible) if mask & (1 << k))
            check_presentation(n, edges, counters)
            if n <= 4:
                p = tuple(Q(rng.randrange(1, 20), 20) for _ in range(n))
                check_normalized_model(n, edges, p, counters)
    # Relabeling, cycles, and exchangeable tied parameter samples are separate fixtures.
    for n in range(2, 7):
        for _ in range(12):
            labels = list(range(n))
            rng.shuffle(labels)
            edges = tuple((labels[i], labels[j]) for i, j in combinations(range(n), 2)
                          if rng.randrange(2))
            check_presentation(n, edges, counters)
            p = tuple(Q(rng.randrange(1, 30), 30) for _ in range(n))
            check_normalized_model(n, edges, p, counters)
    check_presentation(3, ((0, 1), (1, 2), (2, 0)), counters)

    chains = []
    for n in range(1, 11):
        edges = tuple((i, i + 1) for i in range(n - 1))
        assert count_ideals(n, edges) == 1
        chains.append({'parameters': n, 'explanations': n, 'mass': str(Q(1, factorial(n)))})
        for N in (0, 1, n, 10*n):
            mass = Q(1, factorial(n))
            assert 1 - (1 - mass) ** N <= N * mass

    # At this point the baseline is not MAP, but its genuine soft posterior is 1/4.
    p = (Q(3, 4), Q(1, 4))
    edges = ((0, 1),)
    scores = [all_success_score(p, edge) for edge in (None,) + edges]
    assert not selected(p, edges) and scores[0] / sum(scores) == Q(1, 4)
    # Equal coordinates: a tied exchangeable law has MAP event mass 1, so no-ties matters.
    assert selected((Q(1, 2), Q(1, 2)), edges)
    # Ordered, nonexchangeable supports likewise have event mass 1, rather than 1/2.
    assert all(selected((Q(a, 20), Q(b, 20)), edges)
               for a in range(1, 10) for b in range(11, 20))

    result = {'status': 'passed', **counters,
              'chain_examples': chains,
              'soft_posterior_counterexample': 'MAP indicator 0; soft posterior 1/4',
              'assumption_counterexamples': ['exchangeable tied law', 'nonexchangeable separated supports'],
              'arithmetic': 'exact integers and fractions',
              'lean_compiled': False,
              'scope': 'Finite checks support the proofs; they do not establish universal theorems or novelty.'}
    target = Path(__file__).with_name('results.json')
    target.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
