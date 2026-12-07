"""Exact finite checks for the two-child Bayes update and periodic cutset model."""

from fractions import Fraction
from functools import cache
from itertools import combinations
import json


def inner(a, b):
    return sum(x * y for x, y in zip(a, b)) / len(a)


def child_law(rate, amplitude):
    """Post-edge deviations with the same variance for every amplitude."""
    active = Fraction(1, amplitude * amplitude)
    return [
        (active / 5, tuple(rate * amplitude * (5 * (i == j) - 1) for i in range(5)))
        for j in range(5)
    ] + [(1 - active, (Fraction(0),) * 5)]


def join(left, right):
    output = []
    for mass_left, a in left:
        for mass_right, b in right:
            raw = tuple((1 + x) * (1 + y) for x, y in zip(a, b))
            normalization = sum(raw) / 5
            assert normalization > 0
            deviations = tuple(t / normalization - 1 for t in raw)
            output.append((mass_left * mass_right * normalization, deviations))
    assert sum(mass for mass, _ in output) == 1
    return output


def paired_checks():
    cases = 0
    quadratic_tests = 0
    for denominator in (1000, 2000, 3000, 10000):
        rate = Fraction(1, denominator)
        child_variance = 8 * rate**2
        edge_variance = child_variance / 2
        for amplitude_left in (1, 2, 3):
            left = child_law(rate, amplitude_left)
            assert sum(weight * inner(a, a) for weight, a in left) == edge_variance
            for amplitude_right in (1, 2, 3):
                right = child_law(rate, amplitude_right)
                output = join(left, right)
                variance = sum(mass * inner(u, u) for mass, u in output)
                fourth = sum(mass * inner(u, u)**2 for mass, u in output)
                assert variance >= child_variance + child_variance**2 / 32
                assert fourth <= 9 * variance**2
                for i, j in combinations(range(5), 2):
                    tv = sum(mass * abs(u[i] - u[j]) for mass, u in output) / 2
                    assert variance / 4 <= tv
                coefficient = (variance - child_variance) / child_variance**2
                assert abs(coefficient - Fraction(1, 16)) <= 12 * rate
                cross = sum(
                    pa * pb * inner(a, b)**2
                    for pa, a in left
                    for pb, b in right
                )
                assert cross == edge_variance**2 / 4
                quadratic_tests += 1
                cases += 1
    return cases, quadratic_tests


def reset(h, nu):
    return [[h * (i == j) + (1 - h) * nu[j] for j in range(5)] for i in range(5)]


def compose(left, right):
    return [
        [sum(left[i][k] * right[k][j] for k in range(len(right)))
         for j in range(len(right[0]))]
        for i in range(len(left))
    ]


def noise_checks():
    checks = 0
    uniform = [Fraction(1, 5)] * 5
    priors = [uniform, [Fraction(1)] + [Fraction(0)] * 4,
              [Fraction(i, 15) for i in range(1, 6)]]
    for h in (Fraction(0), Fraction(1, 17), Fraction(1, 2), Fraction(1)):
        for nu in priors:
            garble = [
                [Fraction(i == j, 5) + (1 - h / 5) * uniform[j] - (1 - h) * nu[j] / 5
                 for j in range(5)]
                for i in range(5)
            ]
            assert all(sum(row) == 1 and min(row) >= 0 for row in garble)
            assert compose(reset(h, nu), garble) == reset(h / 5, uniform)
            checks += 1
        erasure = [[h * (i == j) for j in range(5)] + [1 - h] for i in range(5)]
        fill = [[Fraction(i == j) for j in range(5)] for i in range(5)] + [uniform]
        assert compose(erasure, fill) == reset(h, uniform)
        checks += 1
    return checks


def cutset_checks():
    count = 0
    mixed_count = 0
    for binary_levels in (1, 2, 3, 4):
        def arity(depth):
            return 1 if depth % (binary_levels + 1) == binary_levels else 2

        @cache
        def level(depth):
            if depth == 0:
                return ((),)
            return tuple(path + (child,) for path in level(depth - 1)
                         for child in range(arity(depth - 1)))

        @cache
        def views(depth, stop_depth):
            result = [((),)]
            if depth < stop_depth:
                below = views(depth + 1, stop_depth)
                if arity(depth) == 1:
                    result.extend(tuple((0,) + end for end in child) for child in below)
                else:
                    result.extend(
                        tuple((0,) + end for end in left) + tuple((1,) + end for end in right)
                        for left in below for right in below
                    )
            return result

        for depth in range(5):
            for cut in views(0, depth):
                assert all(path in level(len(path)) for path in cut)
                assert all(sum(end[:len(path)] == path for path in cut) == 1
                           for end in level(depth))
                assert sum(Fraction(1, len(level(len(path)))) for path in cut) == 1
                count += 1
                mixed_count += len({len(path) for path in cut}) > 1
    return count, mixed_count


def phase_checks():
    checks = 0
    for a in (Fraction(1, 2), Fraction(1, 7), Fraction(1, 17)):
        length = int(64 / a)
        targets = [a * (1 - Fraction(phase, 2 * length)) for phase in range(length + 1)]
        assert targets[-1] == targets[0] / 2
        for parent, child in zip(targets, targets[1:]):
            assert child < parent <= child + child**2 / 32
            checks += 1
    return checks


if __name__ == "__main__":
    pairs, coefficients = paired_checks()
    cutsets, mixed = cutset_checks()
    print(json.dumps({
        "exact_two_child_moment_checks": pairs,
        "quadratic_coefficient_and_covariance_checks": coefficients,
        "reset_and_erasure_channel_compositions": noise_checks(),
        "complete_cutset_views": cutsets,
        "cutsets_with_mixed_depths": mixed,
        "phase_increment_checks": phase_checks(),
    }, indent=2))
