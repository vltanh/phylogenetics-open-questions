#!/usr/bin/env python3
"""Exact determinant, latent gauge and pattern-bound checks for small Markov trees."""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod
from random import Random


PARENTS = [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6)]
LEAVES = (3, 4, 5, 6)


def determinant(matrix):
    r = len(matrix)
    return sum((-1)**sum(p[i] > p[j] for i, j in combinations(range(r), 2)) *
               prod(matrix[i][p[i]] for i in range(r)) for p in permutations(range(r)))


def matrix_relabel(matrix, from_state, to_state):
    """Images of old states are given by the two bijections."""
    r = len(matrix)
    answer = [[0] * r for _ in range(r)]
    for i, j in product(range(r), repeat=2):
        answer[from_state[i]][to_state[j]] = matrix[i][j]
    return answer


def pattern_table(root, matrices):
    r = len(root)
    results = {}
    for pattern in product(range(r), repeat=4):
        weights = []
        for hidden in product(range(r), repeat=3):
            states = (*hidden, *pattern)
            weights.append(root[states[0]] * prod(
                matrices[e][states[i]][states[j]] for e, (i, j) in enumerate(PARENTS)
            ))
        results[pattern] = sum(weights)
    return results


def optimum_changes(pattern, r):
    def cost(hidden):
        states = (*hidden, *pattern)
        return sum(states[u] != states[v] for u, v in PARENTS)
    return min(cost(hidden) for hidden in product(range(r), repeat=3))


def preferred(matrix):
    order = tuple(max(range(len(row)), key=row.__getitem__) for row in matrix)
    assert len(set(order)) == len(order)
    return order


def recover_gauges(matrices, r):
    prefixes = {0: tuple(range(r))}
    for m, (u, v) in zip(matrices, PARENTS):
        priority = preferred(m)
        prefixes[v] = tuple(priority[i] for i in prefixes[u])
    common = prefixes[LEAVES[0]]
    assert all(prefixes[v] == common for v in LEAVES)
    return {v: tuple(common[perm.index(i)] for i in range(r)) for v, perm in prefixes.items()}


def check_model(r, root, generator, seed):
    rng = Random(seed)
    delta = F(1, 300000 * r**r)
    ordinary = []
    for _ in PARENTS:
        matrix = [list(generator(r, i, delta, rng)) for i in range(r)]
        for i, row in enumerate(matrix):
            row[i] = 1 - sum(row)
        ordinary.append(matrix)
    latent = {u: tuple(rng.sample(range(r), r)) for u in range(3)}
    latent.update({u: tuple(range(r)) for u in LEAVES})
    matrices = [matrix_relabel(m, latent[u], latent[v]) for m, (u, v) in zip(ordinary, PARENTS)]
    mixed_root = [root[latent[0].index(i)] for i in range(r)]
    probabilities = pattern_table(mixed_root, matrices)
    assert probabilities == pattern_table(root, ordinary)
    assert sum(probabilities.values()) == 1
    a = [probabilities[(i,) * 4] for i in range(r)]
    residual = 1 - sum(a)
    lower = prod(a) - residual
    largest_perturbation = 0
    for u, v in combinations(range(4), 2):
        joint = [[F(0)] * r for _ in range(r)]
        for pattern, value in probabilities.items():
            joint[pattern[u]][pattern[v]] += value
        assert determinant(joint) >= lower
        assert sum(joint[i][j] for i in range(r) for j in range(r) if i != j) <= residual
        largest_perturbation = max(largest_perturbation, prod(a) - determinant(joint))
    assert largest_perturbation <= residual
    corrected = recover_gauges(matrices, r)
    gauged = [matrix_relabel(m, corrected[u], corrected[v]) for m, (u, v) in zip(matrices, PARENTS)]
    assert gauged == ordinary
    if root == [F(1, r)] * r:
        normalizer = F(1, r**r)
    else:
        assert all(sum(root[i] * m[i][j] for i in range(r)) == root[j]
                   for m in ordinary for j in range(r))
        normalizer = prod(root)
    eta = 1 - lower/normalizer
    assert 0 < eta < F(1, 5)
    assert all(abs(determinant(m)) >= 1 - eta for m in matrices)
    assert min(mixed_root) >= normalizer * (1 - eta)
    rho = 2 * len(PARENTS) * (r - 1) * eta
    assert rho <= F(1, 2)
    for pattern, value in probabilities.items():
        j = optimum_changes(pattern, r)
        assert value <= 2 * r * rho**j
    return len(probabilities)


def arbitrary_row(r, i, delta, rng):
    return (0 if i == j else rng.randrange(1, 8) * delta for j in range(r))


def stationary_row(r, i, delta, rng):
    del rng
    return (0 if i == j else F(2*(j+1), r*(r+1)) * delta for j in range(r))


def check_rational_witness(r):
    n = 20
    s = len(PARENTS)
    q = F(1, n * s)
    d = 1 - (r - 1)*q
    witness = [[d if i == j else q for j in range(r)] for i in range(r)]
    root = [F(1,r)] * r
    table = pattern_table(root, [witness] * s)
    assert all(table[(i,)*4] >= root[i]*d**s for i in range(r))
    for pattern, value in table.items():
        ell = optimum_changes(pattern, r)
        assert value >= min(root) * q**ell * d**s


def main():
    tables = 0
    patterns = 0
    for r in (2, 3, 4):
        uniform = [F(1, r)] * r
        stationary = [F(2*(i+1), r*(r+1)) for i in range(r)]
        for seed in range(4):
            patterns += check_model(r, uniform, arbitrary_row, seed)
            patterns += check_model(r, stationary, stationary_row, seed)
            tables += 12
        check_rational_witness(r)
    print({'pair_determinant_tables': tables, 'pattern_upper_bounds': patterns,
           'rational_witness_alphabets': 3})


if __name__ == '__main__':
    main()
