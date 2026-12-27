"""Check the synthetic star comparison by full pattern enumeration and normal equations."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod


FIDE = (1, 8, 7, 8, 3, 9)
STATES = range(4)
LEAVES = range(6)
SPLITS = tuple(combinations(LEAVES, 2)) + ((0, 1, 2),)
TRUE_LENGTHS = {(0, 1): 1, (4, 5): 1, (0, 1, 2): 5}


def likelihood_derivatives(pattern):
    transition = [[10 + (3 if state == x else -1) * f for state in STATES]
                  for x, f in zip(pattern, FIDE, strict=True)]
    star_sum = sum(prod(row[state] for row in transition) for state in STATES)
    pendant = [
        sum(4 * (transition[i][state] - 10)
            * prod(transition[j][state] for j in LEAVES if i != j)
            for state in STATES)
        for i in LEAVES
    ]
    directions = []
    for split in SPLITS:
        left = [prod(transition[i][a] for i in split) for a in STATES]
        right = [prod(transition[i][b] for i in LEAVES if i not in split) for b in STATES]
        directions.append(sum(left[a] * (1 - 4 * (a == b)) * right[b]
                              for a, b in product(STATES, repeat=2)))
    return star_sum, tuple(pendant + directions)


def solve_system(matrix, rhs):
    rows = [list(row) + [value] for row, value in zip(matrix, rhs, strict=True)]
    for i in LEAVES:
        pivot = max(range(i, len(rows)), key=lambda j: abs(rows[j][i]))
        assert rows[pivot][i]
        rows[i], rows[pivot] = rows[pivot], rows[i]
        value = rows[i][i]
        rows[i] = [entry / value for entry in rows[i]]
        for j in LEAVES:
            if j != i:
                weight = rows[j][i]
                rows[j] = [own - weight * eliminated
                           for own, eliminated in zip(rows[j], rows[i], strict=True)]
    return [row[-1] for row in rows]


def main():
    rows = Counter(likelihood_derivatives(pattern) for pattern in product(STATES, repeat=6))
    derivative_count = len(LEAVES) + len(SPLITS)
    gram = [[Fraction() for _ in range(derivative_count)] for _ in range(derivative_count)]
    for (mass, vector), count in rows.items():
        weight = Fraction(count, mass * 64 * 40**6)
        for i, left in enumerate(vector):
            for j in range(i, derivative_count):
                gram[i][j] += weight * left * vector[j]
    for i in range(derivative_count):
        for j in range(i):
            gram[i][j] = gram[j][i]

    normal = [row[:len(LEAVES)] for row in gram[:len(LEAVES)]]
    scores = {}
    for i, split in enumerate(SPLITS[:-1], start=len(LEAVES)):
        coefficients = solve_system(normal, [gram[i][j] for j in LEAVES])

        def shrink(j):
            return gram[i][j] - sum(coefficients[h] * gram[h][j] for h in LEAVES)

        length = shrink(i)
        assert length > 0
        dot = sum(weight * shrink(len(LEAVES) + SPLITS.index(edge))
                  for edge, weight in TRUE_LENGTHS.items())
        scores[split] = max(dot, 0) ** 2 / length

    wrong = scores.pop((1, 2))
    assert 318 < wrong < 320
    assert 179 < max(scores.values()) < 180
    assert 10 < max(scores[(0, 1)], scores[(4, 5)]) < 11
    print("Independent exact normal equations agree on the first-split ordering.")


if __name__ == "__main__":
    main()
