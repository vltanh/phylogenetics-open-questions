"""Check the first-merge certificate using exact rational arithmetic."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod

TAXA = tuple(range(6))
STATES = tuple(range(4))
PENDANTS = (1, 8, 7, 8, 3, 9)
PAIRS = tuple(combinations(TAXA, 2))
MIDDLE_SPLIT = (0, 1, 2)
TRUTH = {(0, 1): 1, (4, 5): 1, MIDDLE_SPLIT: 5}
FALSE_WINNER = (1, 2)


def canonical_pattern(pattern):
    labels = {}
    return tuple(labels.setdefault(state, len(labels)) for state in pattern)


def star_data(pattern, splits):
    kernel = [
        tuple(10 + (4 * (root == pattern[i]) - 1) * PENDANTS[i] for root in STATES)
        for i in TAXA
    ]

    def total(subset):
        return sum(prod(kernel[i][root] for i in subset) for root in STATES)

    mass = total(TAXA)
    pendants = tuple(
        4 * sum(
            (kernel[i][root] - 10) * prod(kernel[j][root] for j in TAXA if j != i)
            for root in STATES
        )
        for i in TAXA
    )
    interiors = tuple(
        total(side) * total(tuple(i for i in TAXA if i not in side)) - 4 * mass
        for side in splits
    )
    return mass, pendants + interiors


def fisher_matrix(splits):
    """All derivatives use denominator 16*40^6, and mass uses 4*40^6."""
    counts = Counter(canonical_pattern(pattern) for pattern in product(STATES, repeat=6))
    assert sum(counts.values()) == 4**6 and len(counts) == 187
    size = len(TAXA) + len(splits)
    upper = [[Fraction() for _ in range(size)] for _ in range(size)]
    total_mass = 0
    total_derivatives = [0] * size
    for pattern, count in counts.items():
        mass, derivatives = star_data(pattern, splits)
        total_mass += mass * count
        for i, derivative in enumerate(derivatives):
            total_derivatives[i] += derivative * count
        weight = Fraction(count, mass * 64 * 40**6)
        for i, left in enumerate(derivatives):
            for j in range(i, size):
                upper[i][j] += weight * left * derivatives[j]
    assert total_mass == 4 * 40**6
    assert total_derivatives == [0] * size
    return [[upper[min(i, j)][max(i, j)] for j in range(size)] for i in range(size)]


def eliminate_pendants(matrix):
    """Remove pendant directions by successive Schur complements."""
    for _ in TAXA:
        pivot = matrix[0][0]
        assert pivot > 0
        matrix = [
            [matrix[i][j] - matrix[i][0] * matrix[0][j] / pivot for j in range(1, len(matrix))]
            for i in range(1, len(matrix))
        ]
    return matrix


def scores():
    splits = PAIRS + (MIDDLE_SPLIT,)
    reduced = eliminate_pendants(fisher_matrix(splits))
    assert all(reduced[i][i] > 0 for i in range(len(PAIRS)))
    gains = {}
    for i, pair in enumerate(PAIRS):
        directional = sum(reduced[i][splits.index(side)] * weight for side, weight in TRUTH.items())
        gains[pair] = max(directional, 0) ** 2 / reduced[i][i]
    return gains


def verify():
    gains = scores()
    winner = gains.pop(FALSE_WINNER)
    next_best = max(gains.values())
    best_true = max(gains[pair] for pair in TRUTH if len(pair) == 2)
    assert 318 < winner < 320
    assert 179 < next_best < 180
    assert 10 < best_true < 11
    assert winner > 30 * best_true
    print(f"False winner {FALSE_WINNER}: {float(winner):.6f}")
    print(f"Highest other score: {float(next_best):.6f}")
    print(f"Highest true-cherry score: {float(best_true):.6f}")
    for pair, gain in sorted({**gains, FALSE_WINNER: winner}.items()):
        print(pair, f"{float(gain):.6f}")


if __name__ == "__main__":
    verify()
