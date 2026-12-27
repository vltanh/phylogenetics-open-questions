#!/usr/bin/env python3
"""Exact finite checks for scores and clustering on artificial symbols."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import prod


def profile(word):
    counts = Counter(zip(word, word[1:]))
    return word[0], tuple(sorted(counts.items()))


@cache
def tails(start, counts):
    if not counts:
        return ((),)
    words = []
    for index, ((a, b), number) in enumerate(counts):
        if a == start:
            remaining = counts[:index] + counts[index + 1:]
            if number > 1:
                remaining = counts[:index] + (((a, b), number - 1),) + counts[index + 1:]
            words.extend((b,) + rest for rest in tails(b, remaining))
    return tuple(words)


def type_class(word):
    head, counts = profile(word)
    return [(head,) + suffix for suffix in tails(head, counts)]


def toolkit_score(left, right):
    """A synthetic score with length, composition and order effects."""
    return (len(left) + len(right) + 2 * (sum(left) + sum(right))
            + sum(x == y for x, y in zip(left, right)))


def score_matrix(dataset, score=toolkit_score):
    return {(i, j): score(dataset[i], dataset[j])
            for i, j in combinations(range(len(dataset)), 2)}


def rank_rows(matrices):
    return [
        {edge: Fraction(sum(ref[edge] >= val for ref in matrices), len(matrices))
         for edge, val in matrix.items()}
        for matrix in matrices
    ]


def ordered(a, b):
    return (a, b) if a < b else (b, a)


def wpgma(distance):
    active = dict()
    for (i, j), value in distance.items():
        active[(i,), (j,)] = Fraction(value)
    leaves = {i for pair in distance for i in pair}
    clusters = {(i,) for i in leaves}
    merges = []
    while len(clusters) > 1:
        left, right = min(active, key=lambda edge: (active[edge], edge))
        joined = tuple(sorted(left + right))
        merges.append((joined, active[left, right]))
        other = clusters - {left, right}
        update = {
            ordered(joined, q): (active[ordered(left, q)] + active[ordered(right, q)]) / 2
            for q in other
        }
        active = {edge: d for edge, d in active.items() if set(edge) <= other}
        active.update(update)
        clusters = other | {joined}
    return merges


def clipped(scores, rank):
    quantile = sorted(scores.values())[rank - 1]
    return {edge: max(0, quantile - score) for edge, score in scores.items()}


def replay(score_rows):
    evidence = [
        [(group, -distance) for group, distance in wpgma(ranks) if len(group) >= 3]
        for ranks in rank_rows(score_rows)
    ]
    maxima = [max((value for _, value in row), default=float('-inf')) for row in evidence]
    return [
        {group: Fraction(sum(value <= best for best in maxima), len(maxima))
         for group, value in row}
        for row in evidence
    ]


def holm(pairs, level):
    rejected = set()
    for i, edge in enumerate(sorted(pairs, key=lambda edge: (pairs[edge], edge))):
        if pairs[edge] > level / (len(pairs) - i):
            break
        rejected.add(edge)
    return rejected


def same_component(vertices, edges):
    reached = {vertices[0]}
    while True:
        extended = reached | {j for u, v in edges for i, j in ((u, v), (v, u)) if i in reached}
        if extended == reached:
            return set(vertices) <= reached
        reached = extended


if __name__ == '__main__':
    a = (0, 0, 1, 0)
    b = (0, 0, 0, 1, 0)
    c = (1, 1, 0, 1)
    classes = [type_class(word) for word in (a, b, c)]
    assert list(map(len, classes)) == [2, 3, 2]
    transitions = {(0, 0): Fraction(1, 4), (0, 1): Fraction(3, 4),
                   (1, 0): Fraction(1, 5), (1, 1): Fraction(4, 5)}
    for observed, words in zip((a, b, c), classes):
        assert set(words) == {x for x in product((0, 1), repeat=len(observed))
                              if profile(x) == profile(observed)}
        assert len({prod(transitions[edge] for edge in zip(x, x[1:])) for x in words}) == 1
    print('PASS: exact conditional type-class laws at unequal lengths and compositions')

    reference = {(0, 1): 70, (0, 2): 60, (0, 3): 10,
                 (1, 2): 30, (1, 3): 40, (2, 3): 20}
    reference_merges = [group for group, _ in wpgma(clipped(reference, 4))]
    assert sum(value == 0 for value in clipped(reference, 4).values()) == 3
    for changes in product((-1, 0, 1), repeat=len(reference)):
        perturbed = {key: value + change for (key, value), change
                     in zip(reference.items(), changes)}
        assert [group for group, _ in wpgma(clipped(perturbed, 4))] == reference_merges
    print('PASS: clipped-tie WPGMA stability on all 729 score perturbations')

    score_support = [score_matrix(words) for words in product(*classes)]
    global_counts, pair_counts = Counter(), Counter()
    for replicate in product(score_support, repeat=3):
        reports = replay(replicate)
        global_counts[min(reports[0].values())] += 1
        pair_counts[rank_rows(replicate)[0][0, 1]] += 1
        order = (2, 0, 1)
        assert replay([replicate[b] for b in order]) == [reports[b] for b in order]
    for counts in (pair_counts, global_counts):
        assert all(sum(n for p, n in counts.items() if p <= level)
                   <= level * len(score_support)**3
                   for level in (Fraction(1, 3), Fraction(2, 3), Fraction(1)))
    print('PASS: finite rank and whole-hierarchy replay calibration on 1,728 batches')

    for k in range(2, 9):
        sample = type_class((0, 1) + (0,) * k)
        assert len(sample) == k
        positive = sum(len(set(words)) < 3 for words in product(sample, repeat=3))
        joint = Fraction(positive, k**3)
        independent = 1 - (1 - Fraction(1, k))**3
        assert joint == Fraction(3, k) - Fraction(2, k**2) > independent
    print('PASS: pair-independent maximum underestimates the shared-word null')

    weak_chord = {(0, 1): Fraction(1, 200), (1, 2): Fraction(1, 125),
                  (0, 2): Fraction(9, 10)}
    edges = holm(weak_chord, Fraction(1, 20))
    assert len(edges) == 2 and same_component((0, 1, 2), edges)
    for flip in (False, True):
        false_groups = 0
        for j in range(1, 13):
            tests = {(0, 1): Fraction(0), (0, 2): Fraction(j, 12),
                     (1, 2): Fraction(13 - j if flip else j, 12)}
            edges = holm(tests, Fraction(1, 4))
            false_groups += any(same_component(group, edges) for group in ((0, 2), (1, 2)))
        assert Fraction(false_groups, 12) <= Fraction(1, 4)
    print('PASS: Holm-connected group certificates with dependent null tests')
