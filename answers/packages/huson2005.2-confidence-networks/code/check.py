"""Reproducible exact and synthetic checks of the confidence network code."""

from fractions import Fraction
from itertools import combinations, permutations
from math import factorial, sqrt
from random import Random

from intervals import circular_coordinates, confidence_intervals, confidence_network, take_rank


def check_inverse():
    checked = 0
    for taxa in range(3, 11):
        for i, j in combinations(range(taxa), 2):
            part = set(range(i, j))
            matrix = [
                [Fraction((a in part) != (b in part)) for b in range(taxa)]
                for a in range(taxa)
            ]
            vector = dict(circular_coordinates(matrix))
            assert all(value == ((a, b) == (i, j)) for (a, b), value in vector.items())
            checked += 1
    return checked


def check_weighted_helmert():
    def multiply(xs, ys):
        return sum(a * b / w for a, b, w in zip(xs, ys, weights))

    checked = 0
    for n in range(2, 16):
        weights = [Fraction(2 * i + 1, i + 2) for i in range(n)]
        total = sum(weights)
        # Numerators before square-root normalization. The metric is diag(1 / w).
        rows = [weights]
        squared_norms = [total]
        for i in range(1, n):
            before = sum(weights[:i])
            rows.append([w / before for w in weights[:i]] + [-1] + [0] * (n - i - 1))
            squared_norms.append(1 / before + 1 / weights[i])
        for row, expected in zip(rows, squared_norms):
            assert multiply(row, row) == expected
        for left, right in combinations(rows, 2):
            assert multiply(left, right) == 0
            checked += 1
    return checked


def check_uniform_rank():
    checked = 0
    for n in range(2, 8):
        counts = [0] * (n + 1)
        for perm in permutations(range(n)):
            observed, *calibration = perm
            ordered = sorted(calibration)
            for k in range(n + 1):
                threshold = -1 if k == 0 else n if k == n else ordered[k - 1]
                counts[k] += observed <= threshold
        assert all(Fraction(count, factorial(n)) == Fraction(k, n)
                   for k, count in enumerate(counts))
        checked += factorial(n)

    class ExactCoins:
        def __init__(self, value):
            self.value = value

        def randrange(self, limit):
            assert 0 <= self.value < limit
            return self.value

    for n in range(2, 24):
        for a in [Fraction(1, 20), Fraction(1, 3), Fraction(11, 20)]:
            wanted = n * (1 - a)
            ranks = [take_rank(n, a, ExactCoins(value)) for value in range(wanted.denominator)]
            assert all(0 <= k <= n for k in ranks)
            assert Fraction(sum(ranks), len(ranks)) == wanted
    return checked


def check_distance_entrypoint():
    distances = [
        [[0, i + 1, 4], [i + 1, 0, 5], [4, 5, 0]]
        for i in range(5)
    ]
    expected = confidence_intervals(
        [[value for _, value in circular_coordinates(matrix)] for matrix in distances],
        [1, 1, 1], alpha=Fraction(2, 5), rng=Random(4)
    )
    by_split, rank, critical = confidence_network(
        distances, [1, 1, 1], alpha=Fraction(2, 5), rng=Random(4)
    )
    assert (list(by_split.values()), rank, critical) == expected
    empty, rank, _ = confidence_intervals(
        [[-1], [-1], [-1]], [1], alpha=Fraction(1, 3), rng=Random(3)
    )
    assert rank == 2 and empty[0][0] > empty[0][1]


def check_gaussian_illustration():
    rng = Random(204975)
    n = 12
    replicates = 6500
    precision = [(i + 2) / 5 for i in range(n)]
    theta = [0, 0, 0.2, 0.6]
    scales = [1, 1.4, 2.1, 0.8]
    alpha = Fraction(7, 40)
    joint = 0
    coordinate = [0] * len(theta)
    for _ in range(replicates):
        rows = []
        for w in precision:
            x, y, z = (rng.gauss(0, 1) for _ in range(3))
            # Singular covariance and unequal marginal variances.
            noise = [x, 0.6 * x + 0.8 * y, -x, 0.8 * y + 0.6 * z]
            rows.append([m + 2.3 * a * e / sqrt(w) for m, a, e in zip(theta, scales, noise)])
        boxes, _, _ = confidence_intervals(rows, scales, precisions=precision, alpha=alpha, rng=rng)
        covered = [lo <= m <= hi for (lo, hi), m in zip(boxes, theta)]
        joint += all(covered)
        coordinate = [previous + this for previous, this in zip(coordinate, covered)]
    observed = joint / replicates
    marginals = [count / replicates for count in coordinate]
    assert abs(observed - float(1 - alpha)) < 0.02
    assert max(marginals) - min(marginals) < 0.02
    return observed, marginals


if __name__ == "__main__":
    print(f"{check_inverse()} circular split columns")
    print(f"{check_weighted_helmert()} exact weighted orthogonality checks")
    print(f"{check_uniform_rank()} permutations for finite rank calibration")
    check_distance_entrypoint()
    joint, marginal = check_gaussian_illustration()
    print(f"Gaussian illustration: joint={joint:.4f}; marginal={[round(p, 4) for p in marginal]}")
