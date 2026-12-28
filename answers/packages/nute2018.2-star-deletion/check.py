"""Enumerate every four-lineage Kingman history and Bernoulli taxon subset."""
from fractions import Fraction as F
from itertools import combinations
from math import comb


def coalescences(lineages, probability=F(1)):
    if len(lineages) == 1:
        yield lineages[0], probability
        return
    for i, j in combinations(range(len(lineages)), 2):
        rest = [v for k, v in enumerate(lineages) if k not in (i, j)]
        yield from coalescences(rest + [(lineages[i], lineages[j])],
                                probability / comb(len(lineages), 2))


def restrict(tree, labels):
    if isinstance(tree, str):
        return tree if tree in labels else None
    left, right = (restrict(child, labels) for child in tree)
    if left is None or right is None:
        return left or right
    return left, right


def clades(tree, level, scores):
    if isinstance(tree, str):
        return [tree]
    left, right = (clades(child, level + 1, scores) for child in tree)
    for i in left:
        for j in right:
            scores[tuple(sorted((i, j)))] -= level
    return left + right


def limit_matrix():
    taxa = list('abcdef')
    costs = {p: F(0) for p in combinations(taxa, 2)}
    histories = list(coalescences(['a', 'b', ('c', 'd'), ('e', 'f')]))
    assert len(histories) == 18 and sum(p for _, p in histories) == 1
    for k in range(2, 7):
        for labels in combinations(taxa, k):
            for tree, probability in histories:
                depths = {p: 0 for p in combinations(labels, 2)}
                clades(restrict(tree, labels), 0, depths)
                for pair, cost in depths.items():
                    # For each pair conditioned present, four Bernoulli choices remain.
                    costs[pair] += probability * cost / 16
    return costs


def check_joins(taxa, costs, prefix=()):
    def distance(i, j):
        return 0 if i == j else costs[tuple(sorted((i, j)))]
    sums = {i: sum(distance(i, j) for j in taxa) for i in taxa}
    scores = {pair: (len(taxa) - 2) * distance(*pair) - sum(sums[v] for v in pair)
              for pair in combinations(taxa, 2)}
    best = min(scores.values())
    winners = [p for p, x in scores.items() if x == best]
    if len(taxa) > 4:
        assert all(set(p) in ({'c', 'd'}, {'e', 'f'}) for p in winners)
        for u, v in winners:
            new = ''.join(sorted((u, v)))
            others = [i for i in taxa if i not in (u, v)]
            reduced = costs.copy()
            for i in others:
                reduced[tuple(sorted((i, new)))] = (distance(u, i) + distance(v, i) - distance(u, v)) / 2
            check_joins(others + [new], reduced, prefix + (new,))
    else:
        assert all(len(i) != len(j) for i, j in winners)
        assert scores['a', 'b'] - best == F(1, 144)
        print(' -> '.join(prefix), 'wrong quartet for every final tie; Q gap', F(1, 144))


if __name__ == '__main__':
    matrix = limit_matrix()
    assert matrix['a','b'] == -F(7,16)
    assert matrix['a','c'] == -F(3,8)
    assert matrix['c','e'] == -F(11,36)
    assert matrix['c','d'] == matrix['e','f'] == -F(139,96)
    check_joins(list('abcdef'), matrix)
