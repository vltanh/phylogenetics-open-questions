"""Exact independent checks for projected coverage probabilities."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, prod

from threshold import compositions


def bernoulli_weights(probabilities):
    return {
        bits: prod(p if bit else 1 - p for bit, p in zip(bits, probabilities))
        for bits in product((0, 1), repeat=len(probabilities))
    }


def histogram(columns, indices, alphabet):
    counts = Counter(tuple(row[i] for i in indices) for row in columns)
    return tuple(counts[word] for word in alphabet)


def histogram_mass(counts, weights):
    possibilities = factorial(sum(counts)) // prod(factorial(c) for c in counts)
    return possibilities * prod(weight**count for weight, count in zip(weights, counts))


def overlap_identity(rows, shared):
    alphabet = tuple(product((0, 1), repeat=3))
    projected_alphabet = tuple(product((0, 1), repeat=shared))
    probabilities = (Fraction(2, 3), Fraction(3, 7), Fraction(4, 5))
    count_unique = 3 - shared
    weights = bernoulli_weights(probabilities + probabilities[shared:])
    joint = Counter()
    first = (0, 1, 2)
    second = (*range(shared), *range(3, 3 + count_unique))
    for matrix in product(weights, repeat=rows):
        left = histogram(matrix, first, alphabet)
        right = histogram(matrix, second, alphabet)
        if left == right:
            joint[left] += prod(weights[row] for row in matrix)
    full_mass = tuple(bernoulli_weights(probabilities).values())
    projected_mass = tuple(bernoulli_weights(probabilities[:shared]).values())
    assert set(joint) == set(compositions(rows, 8))
    for counts, mass in joint.items():
        proj = Counter()
        for pattern, count in zip(alphabet, counts):
            proj[pattern[:shared]] += count
        b = histogram_mass(counts, full_mass)
        b_shared = histogram_mass(tuple(proj[word] for word in projected_alphabet), projected_mass)
        assert mass * b_shared == b * b


def exact_failure(probabilities, rows, quota):
    taxa = len(probabilities)
    weights = bernoulli_weights(probabilities)
    all_colors = set(range(4))
    partitions = [
        coloring for coloring in product(range(4), repeat=taxa)
        if tuple(dict.fromkeys(coloring)) == (0, 1, 2, 3)
    ]
    marks = {
        row: tuple({
            color for color, present in zip(coloring, row) if present
        } == all_colors for coloring in partitions)
        for row in weights
    }
    failure = Fraction(0)
    mass = Fraction(0)
    for matrix in product(weights, repeat=rows):
        matrix_mass = prod(weights[row] for row in matrix)
        mass += matrix_mass
        if any(sum(marks[row][j] for row in matrix) < quota for j in range(len(partitions))):
            failure += matrix_mass
    assert mass == 1
    return failure


def filter_bound(classes, rows, quota):
    alphabet = tuple(product((0, 1), repeat=3))
    failure = comb(rows, 4) * prod((1-p**4)**population for p, population in classes)
    for triple in product(classes, repeat=3):
        bounds = []
        for size in range(1, 4):
            for indices in combinations(range(3), size):
                indexed_classes = [triple[i] for i in indices]
                possibilities = prod(population for _, population in indexed_classes)
                probabilities = [p for p, _ in indexed_classes]
                weights = bernoulli_weights(probabilities)
                positions = [tuple(word[i] for i in indices) for word in alphabet]
                bounds.append((possibilities, weights, positions))
        for counts in compositions(rows, 8):
            if counts[-1] >= quota:
                continue
            projected_bounds = []
            for possibilities, weights, positions in bounds:
                projected = Counter()
                for position, count in zip(positions, counts):
                    projected[position] += count
                projected_bounds.append(possibilities * histogram_mass(
                    tuple(projected[word] for word in weights), tuple(weights.values())
                ))
            failure += min(projected_bounds)
    return failure


if __name__ == "__main__":
    for shared in range(4):
        for rows in (1, 2):
            overlap_identity(rows, shared)
    for classes, rows, quota in (
        (((Fraction(999, 1000), 3), (Fraction(99, 100), 1)), 3, 1),
        (((Fraction(99, 100), 3), (Fraction(97, 100), 2)), 3, 1),
        (((Fraction(999, 1000), 3), (Fraction(99, 100), 1)), 3, 2),
    ):
        probabilities = [p for p, population in classes for _ in range(population)]
        assert 0 < exact_failure(probabilities, rows, quota) <= filter_bound(classes, rows, quota) < 1
    print("Exact overlap masses and stratified projected-mass bounds pass.")
