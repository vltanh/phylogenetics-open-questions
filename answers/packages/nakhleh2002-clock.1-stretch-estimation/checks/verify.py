"""Verify a same-law, different-stretch triplet on a known rational rate grid."""
from fractions import Fraction as F
from itertools import combinations, product
from math import log, sqrt


def solve(matrix, target):
    entries = [list(row) + [value] for row, value in zip(matrix, target)]
    n = len(entries)
    for pivot in range(n):
        row = next(i for i in range(pivot, n) if entries[i][pivot])
        entries[pivot], entries[row] = entries[row], entries[pivot]
        value = entries[pivot][pivot]
        entries[pivot] = [entry / value for entry in entries[pivot]]
        for i, row in enumerate(entries):
            if i != pivot and row[pivot]:
                entries[i] = [a - row[pivot] * b for a, b in zip(row, entries[pivot])]
    return [row[-1] for row in entries]


def transform_matrix(decays, rates, powers):
    subsets = [group for k in range(2, 4) for group in combinations(decays, k)]
    moments = []
    for group in subsets:
        base = F(1)
        for entry in group:
            base *= entry
        moments.append([base ** power for power in powers])
    return [[F(1)] * len(rates), rates, *moments]


def transform(matrix, weights):
    return [sum(row[i] * weight for i, weight in enumerate(weights)) for row in matrix]


def direct_law(decays, weights, powers):
    result = {}
    for outcomes in product(range(4), repeat=3):
        mass = F(0)
        for weight, power in zip(weights, powers):
            site = F(0)
            for root in range(4):
                path = F(1, 4)
                for decay, leaf in zip(decays, outcomes):
                    coeff = decay ** power
                    path *= (1 + (3 * coeff if root == leaf else -coeff)) / 4
                site += path
            mass += weight * site
        result[outcomes] = mass
    return result


def free_stretch_square(decays):
    distances = sorted(-log(float(left * right)) for left, right in combinations(decays, 2))
    return distances[-1] / distances[-2]


def ratio_checks():
    for level in (F(1, 20), F(1, 4), F(1, 2)):
        for d in (F(1, 32), F(1), F(3), F(16)):
            low, high = 1 - level, 1 + level
            value = (float(F(2, 3)) ** float(low * d)
                     + float(F(2, 3)) ** float(high * d)) / 2
            effective = log(value) / log(2 / 3)
            assert float(low * d) < effective < float(d)


def main():
    old = [F(3, 4), F(2, 3), F(1, 2)]
    powers = list(range(15, 26, 2))
    rates = [F(p, 20) for p in powers]
    first_weights = [F(1, 6)] * 6
    initial_target = transform(transform_matrix(old, rates, powers), first_weights)
    for shift in range(12, 50):
        second = [old[0] - F(1, 2**shift), *old[1:]]
        second_weights = solve(transform_matrix(second, rates, powers), initial_target)
        if min(second_weights) > 0:
            break
    else:
        raise AssertionError('No positive second weight vector')
    assert second != old and second_weights != first_weights
    assert sum(second_weights) == 1
    assert sum(r * w for r, w in zip(rates, second_weights)) == 1
    assert direct_law(old, first_weights, powers) == direct_law(second, second_weights, powers)
    assert free_stretch_square(old) > free_stretch_square(second)
    ratio_checks()
    print(f'Checked equality of all 64 rational JC pattern probabilities (shift 2^-{shift}).')
    print(f'Free stretches: {sqrt(free_stretch_square(old)):.12f}, '
          f'{sqrt(free_stretch_square(second)):.12f}.')


if __name__ == '__main__':
    main()
