"""Exact Markov likelihood, explicit state parsimony and confidence event checks."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

from check import binomial_tail


SPLITS = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))


def distribution(frequencies, leaves, root, edges):
    alphabet = range(len(frequencies))
    vertices = {v for a, b, _ in edges for v in (a, b)}
    assert vertices == set(range(len(vertices)))
    mass = defaultdict(F)
    for assignment in product(alphabet, repeat=len(vertices)):
        weight = frequencies[assignment[root]] * prod(
            (1 - fresh) * (assignment[a] == assignment[b]) +
            fresh * frequencies[assignment[b]]
            for a, b, fresh in edges
        )
        if weight:
            mass[tuple(assignment[i] for i in range(leaves))] += weight
    assert sum(mass.values()) == 1
    return mass


def costs(pattern, alphabet):
    result = []
    for a, b, c, d in SPLITS:
        result.append(min(
            (pattern[a] != x) + (pattern[b] != x) + (x != y) +
            (pattern[c] != y) + (pattern[d] != y)
            for x, y in product(alphabet, repeat=2)
        ))
    return tuple(result)


def evidence(pattern, alphabet):
    scores = costs(pattern, alphabet)
    base = max(scores)
    support = tuple(base - score for score in scores)
    assert sum(support) <= 1
    return support


def sum_counts(sites, frequencies):
    result = {(0, 0, 0): F(1)}
    for replacements in sites:
        tree = [(4, 0), (4, 1), (4, 5), (5, 2), (5, 3)]
        distribution_one = distribution(frequencies, 4, 4, [
            (a, b, fresh) for (a, b), fresh in zip(tree, replacements, strict=True)
        ])
        triples = defaultdict(F)
        for pattern, mass in distribution_one.items():
            triples[evidence(pattern, range(len(frequencies)))] += mass
        update = defaultdict(F)
        for running, p in result.items():
            for current, q in triples.items():
                update[tuple(a + b for a, b in zip(running, current, strict=True))] += p*q
        result = update
    return result


def quartet_checks():
    interior = [(F(1, 5), F(2, 5), F(3, 5), F(2, 3), F(3, 4)),
                (F(7, 8), F(1, 7), F(1, 3), F(1, 3), F(4, 7)),
                (0, F(3, 5), F(1, 5), 1, 0)]
    closed = [(0, 1, 0, 0, 1)] * len(interior)
    for pi in ((F(1, 2), F(1, 2)), (F(1, 4),) * 4,
               (F(1, 2), F(1, 3), F(1, 9), F(1, 18)),
               (F(14, 17), F(2, 17), F(1, 17), 0), (F(1), 0)):
        b = sum(p*p*(1-p) for p in pi)
        for sites in (interior, closed):
            mass = sum_counts(sites, pi)
            for h in range(1, len(sites) + 2):
                reject = sum(p for (a, x, y), p in mass.items() if max(x, y) - a >= h)
                wrong = sum(p for (a, x, y), p in mass.items()
                            if x - max(a, y) >= h or y - max(a, x) >= h)
                tail = binomial_tail(len(sites), b, h)
                assert 0 <= wrong <= reject <= tail
                if sites is closed:
                    assert wrong == reject == tail


def cutoff(n, probability, level):
    return next(h for h in range(1, n + 2) if binomial_tail(n, probability, h) <= level)


def simultaneous_check():
    splits = list(combinations(range(5), 4))
    pi = (F(1, 2), F(1, 2))
    edges = [(5, 0), (5, 1), (5, 6), (6, 2), (6, 7), (7, 3), (7, 4)]
    rate_sets = ((F(1, 3), F(1, 2), F(2, 5), F(1, 4), F(1, 2), F(2, 3), F(2, 5)),
                 (F(3, 5), F(1, 4), F(1, 4), F(3, 4), F(1, 2), F(1, 4), F(1, 5)),
                 (F(4, 5), F(1, 6), F(1, 3), F(1, 2), F(2, 5), F(3, 4), F(1, 2)))
    alpha = F(1, 8)
    assert cutoff(len(rate_sets), F(1, 4), alpha/len(splits)) == len(rate_sets)
    site_events = []
    for rates in rate_sets:
        probabilities = distribution(pi, 5, 5, [
            (a, b, fresh) for (a, b), fresh in zip(edges, rates, strict=True)
        ])
        events = defaultdict(F)
        for pattern, mass in probabilities.items():
            wrong = set()
            for index, subset in enumerate(splits):
                support = evidence(tuple(pattern[i] for i in subset), range(len(pi)))
                wrong.update((index, k) for k in (1, 2) if support[k])
            events[frozenset(wrong)] += mass
        site_events.append(list(events.items()))
    # At cutoff N, exclusion requires the same wrong split at every site.
    exclusion = sum(prod(mass for _, mass in selections)
                    for selections in product(*site_events)
                    if frozenset.intersection(*(events for events, _ in selections)))
    assert 0 < exclusion <= alpha
    assert cutoff(20, F(3, 16), F(1, 20)) == 8
    assert cutoff(20, F(3, 15), F(1, 20)) == 8


if __name__ == "__main__":
    quartet_checks()
    simultaneous_check()
    print("Independent exact likelihood, parsimony error and joint coverage checks passed.")
