"""Check incremental scores and short-distance recovery with exact arithmetic."""

from fractions import Fraction
from itertools import combinations
from math import inf
from random import Random

from check import random_tree, splits, topology
from inc_fnj import best_edge, edge, minimum_spanning_order, reconstruct


def component(tree, start, blocked):
    seen = {start}
    queue = [start]
    for node in queue:
        for child in tree[node]:
            if child != blocked and child not in seen:
                seen.add(child)
                queue.append(child)
    return seen


def direct_scores(tree, votes, allowed):
    scores = dict.fromkeys(allowed, 0)
    for u, v in votes.items():
        same_side = component(tree, v, u) | {u}
        for a, b in allowed:
            scores[a, b] += a in same_side and b in same_side
    return min(allowed, key=lambda p: (-scores[p], p))


def check_scores(rng):
    for size in range(5, 25):
        tree = topology(random_tree(size, rng, 'random'))
        edges = {edge(a, b) for a in tree for b in tree[a]}
        internals = [a for a in tree if len(tree[a]) == 3]
        for _ in range(12):
            votes = {u: rng.choice(sorted(tree[u])) for u in internals if rng.randrange(3)}
            allowed = set(rng.sample(sorted(edges), rng.randrange(1, len(edges) + 1)))
            assert best_edge(tree, votes, allowed) == direct_scores(tree, votes, allowed)
            assert best_edge(tree, votes, None) == direct_scores(tree, votes, edges)


def cut_metric(arcs, size, rng):
    tree = topology(arcs)
    cuts = [(component(tree, a, b), Fraction(rng.randint(8, 20), 8)) for a, b in arcs]
    return [[sum((w for side, w in cuts if (i in side) != (j in side)), Fraction(0))
             for j in range(size)] for i in range(size)]


def check_distorted(rng):
    for size in (7, 11, 19, 37, 55):
        for shape in ('path', 'random'):
            arcs = random_tree(size, rng, shape)
            true = cut_metric(arcs, size, rng)
            observed = [row[:] for row in true]
            for a, b in combinations(range(size), 2):
                observed[a][b] = observed[b][a] = true[a][b] + Fraction(rng.randint(-7, 7), 16)
            threshold = 8 * minimum_spanning_order(observed)[2]
            for a, b in combinations(range(size), 2):
                if min(observed[a][b], true[a][b]) > threshold:
                    corrupted = inf if rng.randrange(2) else threshold + Fraction(1, 8)
                    observed[a][b] = observed[b][a] = corrupted
            assert all(min(observed[a][b], true[a][b]) > threshold or
                       abs(observed[a][b] - true[a][b]) < Fraction(1, 2)
                       for a, b in combinations(range(size), 2))
            assert minimum_spanning_order(observed)[2] * 8 == threshold
            expected = splits(topology(arcs), set(range(size)))
            for cap in (None, 4):
                assert splits(reconstruct(observed, cap=cap)[0], set(range(size))) == expected


if __name__ == '__main__':
    rng = Random(47310)
    check_scores(rng)
    check_distorted(rng)
    print('Direct vote counts and exact distorted-distance reconstructions agree.')
