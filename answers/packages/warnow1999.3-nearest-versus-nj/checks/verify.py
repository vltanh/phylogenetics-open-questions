#!/usr/bin/env python3
"""Check the witness distances, fitted hierarchy, and one CF alignment."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import exp, log


def tree_metric(taxa, cuts):
    return {
        (i, j): sum(length for side, length in cuts if (i in side) != (j in side))
        for i, j in product(taxa, repeat=2)
    }


def symmetric_update(matrix, errors):
    return {
        (i, j): value + errors.get(frozenset((i, j)), 0)
        for (i, j), value in matrix.items()
    }


def norm(first, second):
    return max(abs(value - second[pair]) for pair, value in first.items())


def is_strict_metric(taxa, matrix):
    return (
        all(matrix[i, j] > 0 for i, j in permutations(taxa, 2))
        and all(matrix[i, j] < matrix[i, k] + matrix[k, j]
                for i, j, k in permutations(taxa, 3))
    )


def quartet_sums(matrix, order):
    a, b, c, d = order
    return (matrix[a, b] + matrix[c, d], matrix[a, c] + matrix[b, d],
            matrix[a, d] + matrix[b, c])


def split_signature(taxa, cuts):
    first = taxa[0]
    return {
        frozenset(side if first in side else set(taxa) - side)
        for side in cuts
        if 2 <= len(side) <= len(taxa) - 2
    }


def neighbor_joining(taxa, matrix):
    """Return the internal splits from the standard Q minimization."""
    active = list(taxa)
    distances = matrix.copy()
    descendants = {i: {i} for i in taxa}
    cuts = []
    while len(active) > 3:
        count = len(active)
        totals = {i: sum(distances[i, j] for j in active) for i in active}
        i, j = min(combinations(active, 2), key=lambda pair:
                   (count - 2) * distances[pair] - totals[pair[0]] - totals[pair[1]])
        joined = f'node{count}'
        descendants[joined] = descendants[i] | descendants[j]
        cuts.append(descendants[joined])
        active.remove(i)
        active.remove(j)
        for k in active:
            value = (distances[i, k] + distances[j, k] - distances[i, j]) / 2
            distances[joined, k] = distances[k, joined] = value
        distances[joined, joined] = 0
        active.append(joined)
    return split_signature(taxa, cuts)


def sharp_objective(factor, error, number):
    taxa = 'abc' + 'fghiopq'[:number - 3]
    big_wing = set(taxa[3:])
    # The first internal cut is the contracted edge. The big wing
    # contains a quartet fg|hi, including when more leaves are added.
    fixed_cuts = [({'f', 'g'}, 1), ({'h', 'i'}, 1)] + [
        (set(taxa[3:k]), 1) for k in range(7, number)
    ]
    wings = [({'a'}, 4), ({'b'}, 4), ({'c'}, 4), (big_wing, 1)]
    distal = [({i}, 4) for i in taxa[3:]]
    true_cuts = [({'a', 'b'}, 1)] + wings + distal + fixed_cuts
    contracted_cuts = [(side, w + F(1, 4)) for side, w in wings] + distal + fixed_cuts
    true = tree_metric(taxa, true_cuts)
    contracted = tree_metric(taxa, contracted_cuts)
    errors = {
        frozenset((i, j)): 2 * error * (contracted[i, j] - true[i, j])
        for i, j in combinations(taxa, 2)
    }
    for pair, amount in [('fh', error), ('gi', error), ('fi', -error), ('gh', -error)]:
        errors[frozenset(pair)] = amount
    observed = symmetric_update(true, errors)
    assert is_strict_metric(taxa, observed)
    assert norm(true, observed) == error
    assert norm(contracted, observed) == max(F(1, 2) - error, error)
    scores = sorted(quartet_sums(observed, 'fghi'))
    assert scores[-1] - scores[-2] == 4 * error  # Lower bound on OPT.
    assert neighbor_joining(taxa, observed) == split_signature(taxa, [s for s, _ in true_cuts])
    budget = factor * error - (F(1, 2) - error)
    if budget:
        wrong = tree_metric(taxa, [({'a', 'c'}, budget / 2)] + contracted_cuts)
        assert norm(wrong, observed) <= factor * error
        assert quartet_sums(wrong, 'abcf').index(min(quartet_sums(wrong, 'abcf'))) == 1
    else:
        assert len(set(quartet_sums(contracted, 'abcf'))) == 1


def single_pivot(taxa, pivot, matrix):
    nonpivot = [i for i in taxa if i != pivot]
    levels = {
        (i, j): matrix[i, j] - matrix[pivot, i] - matrix[pivot, j]
        for i, j in permutations(nonpivot, 2)
    }
    paths = levels.copy()
    for k in nonpivot:
        for i, j in permutations(nonpivot, 2):
            if k not in (i, j):
                paths[i, j] = min(paths[i, j], max(paths[i, k], paths[k, j]))
    shift = max(levels[pair] - paths[pair] for pair in paths) / 2
    fitted = matrix.copy()
    for (i, j), height in paths.items():
        fitted[i, j] = min(0, height + shift) + matrix[pivot, i] + matrix[pivot, j]
    return fitted, paths, shift


def pivot_example():
    taxa = 'abcijkl'
    error = F(9, 20)
    internal = [
        ({'b', 'c'}, 1), (set('ijkl'), 1), ({'i', 'k'}, 1), ({'j', 'l'}, 1),
    ]
    true = tree_metric(taxa, internal + [({i}, 4) for i in taxa[1:]] + [({'a'}, F(1, 4))])
    observed = symmetric_update(true, {
        **{frozenset(pair): -error for pair in 'ab ac ai aj kl bi bj ci cj'.split()},
        **{frozenset(pair): error for pair in 'ak al bc ij'.split()},
    })
    assert is_strict_metric(taxa, observed)
    assert norm(true, observed) == error
    fit, paths, shift = single_pivot(taxa, 'a', observed)
    assert shift == 3 * error
    assert paths['b', 'c'] + shift == F(1, 5)
    assert len(set(quartet_sums(fit, 'abci'))) == 1
    assert neighbor_joining(taxa, observed) == split_signature(taxa, [s for s, _ in internal])
    return taxa, true, observed


def finite_alignment(taxa, true, observed):
    # Rescale both trees and add one unit to each nonpivot pendant.
    target = {
        (i, j): value / 4 + (i != 'a') + (j != 'a') if i != j else 0
        for (i, j), value in observed.items()
    }
    translated = {
        (i, j): value / 4 + (i != 'a') + (j != 'a') if i != j else 0
        for (i, j), value in true.items()
    }
    indexed_pairs = list(combinations(range(len(taxa)), 2))
    correlations = {(i, j): exp(-target[taxa[i], taxa[j]]) for i, j in indexed_pairs}
    assert sum(correlations.values()) < 1
    patterns = list(product((-1, 1), repeat=len(taxa)))
    weights = [
        (1 + sum(rho * s[i] * s[j] for (i, j), rho in correlations.items())) / len(patterns)
        for s in patterns
    ]
    length = 100_000
    counts = [round(weight * length) for weight in weights]
    counts[0] += length - sum(counts)
    assert sum(counts) == length and min(counts) > 0
    empirical = dict.fromkeys(target, 0)
    for i, j in indexed_pairs:
        dot_product = sum(count * s[i] * s[j] for count, s in zip(counts, patterns))
        empirical[taxa[i], taxa[j]] = empirical[taxa[j], taxa[i]] = -log(dot_product / length)
    assert is_strict_metric(taxa, empirical)
    assert norm(translated, empirical) < F(1, 8)
    fit, paths, shift = single_pivot(taxa, 'a', empirical)
    assert paths['b', 'c'] + shift > 0.02
    assert max(quartet_sums(fit, 'abci')) - min(quartet_sums(fit, 'abci')) < 1e-12
    return length


if __name__ == '__main__':
    for c in (F(1), F(4, 3), F(3), F(9)):
        endpoint = 1 / (2 * (c + 1))
        for n in (7, 9):
            sharp_objective(c, endpoint, n)
            sharp_objective(c, (endpoint + F(1, 2)) / 2, n)
    witness = pivot_example()
    sites = finite_alignment(*witness)
    print(f'Checked exact rational objective witnesses and the pivot collapse, then a {sites}-site alignment.')
