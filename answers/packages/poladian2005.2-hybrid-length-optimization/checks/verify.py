"""Replay candidate genotypes and independently sum internal JC69 states."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import exp, log
from random import Random

from hybrid import (adjacency, change, cut, decode, history_interval, hybrid,
                    log_likelihood, patristic)


def indexed(tree, n):
    full = (1 << n) - 1
    return {min(e.mask, full ^ e.mask): e.length for e in tree.edges}


def brute_likelihood(tree, patterns):
    n = len(next(iter(patterns)))
    nodes = sorted(set(adjacency(tree.edges)) - set(range(n)))
    score = 0.0
    transition = [exp(-4 * float(e.length) / 3) for e in tree.edges]
    for pattern, count in patterns.items():
        unknown = [i for i, value in enumerate(pattern) if value == -1] + nodes
        total = 0.0
        for labels in product(range(4), repeat=len(unknown)):
            state = dict(enumerate(pattern)) | dict(zip(unknown, labels))
            probability = 0.25
            for edge, fidelity in zip(tree.edges, transition):
                probability *= (1 - fidelity) / 4
                if state[edge.child] == state[edge.parent]:
                    # Undo the off-diagonal multiplication and use P(equal).
                    probability *= (1 + 3 * fidelity) / (1 - fidelity)
            total += probability
        score += count * log(total)
    return score


def random_metric(generator, n):
    random_matrix = [[0] * n for _ in range(n)]
    for i, j in combinations(range(n), 2):
        random_matrix[i][j] = random_matrix[j][i] = generator.randrange(2, 40)
    topology = decode(random_matrix)
    weights = [F(generator.randrange(4, 28), 24) for _ in topology.edges]
    geometry = patristic(n, topology.edges, weights)
    noisy = [list(row) for row in geometry]
    for i, j in combinations(range(n), 2):
        perturbation = F(generator.randrange(-17, 18), 64)
        noisy[i][j] += perturbation
        noisy[j][i] += perturbation
    return tuple(tuple(row) for row in noisy)


def difference(a, b):
    return tuple(tuple(x - y for x, y in zip(left, right))
                 for left, right in zip(a, b))


def check():
    rng = Random(11841)
    floor, ceiling = F(1, 10000), F(8)
    total_shifts = accepted = open_endpoints = 0
    changed_history = 0
    for n in range(4, 9):
        for _ in range(13):
            matrix = random_metric(rng, n)
            original = decode(matrix)
            if any(e.length <= 0 for e in original.edges):
                continue
            base_residual = difference(matrix, patristic(n, original.edges))
            for edge in original.edges:
                # Fixed-history decoding of the cut must change one edge only.
                directional = decode(cut(n, edge.mask), forced=original.history)
                assert [e.length for e in directional.edges] == [
                    int(e == edge) for e in original.edges
                ]
                bound = history_interval(matrix, original, edge, floor, ceiling)
                assert bound.contains(0)
                open_endpoints += bound.lower_open + bound.upper_open
                for shift in {bound.lower, bound.upper, (bound.lower + bound.upper) / 2,
                              F(-1, 8), F(1, 4), F(1, 2), F(1), F(-1), F(0),
                              bound.lower - F(1, 1000), bound.upper + F(1, 1000)}:
                    candidate = change(matrix, edge.mask, shift)
                    next_tree = decode(candidate)
                    same = next_tree.history == original.history
                    positive = all(candidate[i][j] > 0 for i, j in combinations(range(n), 2))
                    good_length = floor <= edge.length + shift <= ceiling
                    assert bound.contains(shift) == (same and positive and good_length)
                    changed_history += not same
                    if bound.contains(shift):
                        assert [e.length for e in next_tree.edges] == [
                            e.length + shift if e == edge else e.length for e in original.edges
                        ]
                        assert difference(candidate, patristic(n, next_tree.edges)) == base_residual
                        accepted += 1
                    total_shifts += 1

    scores_checked = 0
    gains = []
    profiles = []
    for n in range(4, 8):
        for _ in range(4):
            matrix = random_metric(rng, n)
            patterns = Counter(tuple(rng.randrange(4) for _ in range(n)) for _ in range(18))
            patterns.update({(0,) * n: 20, (1,) * n: 13, (2,) * n: 9})
            if n < 6:
                patterns[(-1,) + (1,) * (n - 1)] = 5
            rounds = []
            for preserve in (True, False):
                new_matrix, tree, values = hybrid(matrix, patterns, sweeps=4,
                                                  preserve_history=preserve)
                assert all(a < b for a, b in zip(values, values[1:]))
                assert set(indexed(decode(matrix), n)) == set(indexed(tree, n))
                assert indexed(decode(new_matrix), n) == indexed(tree, n)
                assert abs(log_likelihood(tree.edges, patterns) - brute_likelihood(tree, patterns)) < 1e-9
                scores_checked += 1
                rounds.append(values)
            gains.append(rounds[0][-1] - rounds[0][0])
            profiles.append(rounds[1][-1] - rounds[1][0])
    print(f"{total_shifts:,} genotype shifts, {accepted:,} retained with exact decoded "
          f"lengths, {changed_history:,} changed history, {open_endpoints} open endpoints")
    print(f"{scores_checked} independent JC69 probability checks")
    print(f"History-preserving gains min {min(gains):.6f}, max {max(gains):.6f}; "
          f"additive re-encoding gains min {min(profiles):.6f}, max {max(profiles):.6f}")

    patterns = Counter({(a,) * 4: 45 for a in range(4)})
    patterns.update({(0, 0, 1, 1): 20, (1, 1, 0, 0): 20,
                     (0, 1, 0, 1): 2, (1, 0, 1, 0): 2})
    candidates = []
    for side, pendant, interior in [(3, F(3), F(1, 4)), (5, F(1, 10), F(1, 30))]:
        d = cut(4, side)
        matrix = [[2 * pendant + interior * d[i][j] if i != j else 0
                   for j in range(4)] for i in range(4)]
        _, fitted, values = hybrid(matrix, patterns, sweeps=8)
        assert side in indexed(fitted, 4)
        assert abs(brute_likelihood(fitted, patterns) - values[-1]) < 1e-9
        candidates.append((values[0], values[-1]))
    assert candidates[0][0] < candidates[1][0] and candidates[0][1] > candidates[1][1]
    print(f"Quartet scores switch order after refinement: {candidates}")


if __name__ == "__main__":
    check()
