"""Exact reconstruction of all 15 five-taxon JC likelihood coefficients."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

LEAVES = tuple(range(5))
STATES = tuple(range(4))
PEAKS = (((0, 1), (2, 3)), ((0, 3), (1, 2)))
GENERATING = PEAKS[0]
SCALE = 4 * 8 ** 5


def topology_list():
    return sorted((a, b) for a, b in combinations(combinations(LEAVES, 2), 2)
                  if set(a).isdisjoint(b))


def canonical(pattern):
    names = {}
    return tuple(names.setdefault(state, len(names)) for state in pattern)


PATTERNS = Counter(canonical(pattern) for pattern in product(STATES, repeat=5))


def tangent_rows(pattern):
    kernels = [[5 if state == y else 1 for y in pattern] for state in STATES]
    derivatives = [[8 * (-3 if state == y else 1) for y in pattern] for state in STATES]
    base = sum(prod(row) for row in kernels)
    pendant = [sum(derivatives[state][i] * prod(row[k] for k in LEAVES if k != i)
                   for state, row in enumerate(kernels)) for i in LEAVES]
    internal = {}
    for cherry in combinations(LEAVES, 2):
        outside = tuple(k for k in LEAVES if k not in cherry)
        internal[cherry] = sum(
            (-3 if root == other else 1) * prod(kernels[other][k] for k in cherry)
            * prod(kernels[root][k] for k in outside)
            for root, other in product(STATES, repeat=2))
    signs = (1, -1, -1, 1, 0)
    pendant_cross = sum(
        signs[i] * signs[j] * sum(derivatives[state][i] * derivatives[state][j]
            * prod(row[k] for k in LEAVES if k not in (i, j))
            for state, row in enumerate(kernels))
        for i, j in combinations(LEAVES, 2))
    drift = 16 * sum(internal[cherry] for cherry in GENERATING) + pendant_cross
    return base, pendant, internal, drift


ROWS = [(count, *tangent_rows(pattern)) for pattern, count in PATTERNS.items()]


def solve(matrix, vector):
    """Eliminate a positive-definite principal system in exact arithmetic."""
    size = len(vector)
    augmented = [list(row) + [rhs] for row, rhs in zip(matrix, vector)]
    for col in range(size):
        pivot = augmented[col][col]
        assert pivot > 0
        augmented[col] = [x / pivot for x in augmented[col]]
        for row in range(size):
            if row != col:
                factor = augmented[row][col]
                augmented[row] = [a - factor * b for a, b in zip(augmented[row], augmented[col])]
    return [row[-1] for row in augmented]


def quadratic(topology):
    gram = [[F(0) for _ in range(7)] for _ in range(7)]
    gradient = [F(0) for _ in range(7)]
    for count, base, pendant, inside, drift in ROWS:
        jacobian = pendant + [inside[cherry] for cherry in topology]
        factor = F(count, SCALE * base)
        for i in range(7):
            gradient[i] += factor * drift * jacobian[i]
            for j in range(7):
                gram[i][j] += factor * jacobian[i] * jacobian[j]
    return gram, gradient


def optimum(topology):
    gram, gradient = quadratic(topology)
    solutions = []
    for number in range(3):
        for free_internal in combinations((5, 6), number):
            free = (*LEAVES, *free_internal)
            restricted = solve([[gram[i][j] for j in free] for i in free],
                               [gradient[i] for i in free])
            location = [F(0)] * 7
            for i, value in zip(free, restricted):
                location[i] = value
            if any(location[i] < 0 for i in (5, 6)):
                continue
            residuals = [gradient[i] - sum(gram[i][j] * location[j] for j in range(7))
                         for i in range(7)]
            assert all(residuals[i] == 0 for i in free)
            if all(residuals[i] <= 0 for i in (5, 6) if i not in free):
                value = sum(j * h for j, h in zip(gradient, location)) / 2
                solutions.append((value, *location[5:]))
    assert len(set(solutions)) == 1
    return solutions[0]


def quartet(topology, deleted):
    surviving = next(cherry for cherry in topology if deleted not in cherry)
    other = tuple(sorted(set(LEAVES) - {deleted} - set(surviving)))
    return tuple(sorted((surviving, other)))


def display(topology):
    return ",".join("".join(str(i + 1) for i in cherry) for cherry in topology)


if __name__ == "__main__":
    assert len(PATTERNS) == 51 and sum(PATTERNS.values()) == 1024
    assert sum(count * base for count, base, *_ in ROWS) == SCALE
    assert sum(count * drift for count, _, _, _, drift in ROWS) == 0
    assert set(PEAKS[0]).isdisjoint(PEAKS[1])
    assert all(quartet(PEAKS[0], i) != quartet(PEAKS[1], i) for i in LEAVES)
    scores = {topology: optimum(topology) for topology in topology_list()}
    assert len(scores) == 15
    assert scores[PEAKS[0]][0] == F(48101472911555370428804991552, 12181311412062878919972215)
    assert scores[PEAKS[1]][0] == F(45365294744197291555715368032, 12181311412062878919972215)
    assert min(scores[peak][0] for peak in PEAKS) > 3724
    assert max(entry[0] for topology, entry in scores.items() if topology not in PEAKS) < 3606
    for topology, (coefficient, first, second) in scores.items():
        print(f"{display(topology):5} {float(coefficient):13.6f} "
              f"{float(first):10.6f} {float(second):10.6f} {coefficient}")
    print("Verified strict separation of both peaks and the TBR nonadjacency")
