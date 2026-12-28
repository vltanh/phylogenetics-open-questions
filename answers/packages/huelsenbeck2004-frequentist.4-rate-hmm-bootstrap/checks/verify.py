"""Exact finite checks for the rate-model and block variance identities."""

from fractions import Fraction as Q
from itertools import product


def sequences(size):
    return product((0, 1), repeat=size)


def forward_mass(observed, initial, transition, emission):
    weights = initial
    for index, value in enumerate(observed):
        weights = tuple(weight * emission[state][value]
                        for state, weight in enumerate(weights))
        if index + 1 < len(observed):
            weights = tuple(sum(weights[a] * transition[a][b]
                                for a in range(len(initial)))
                            for b in range(len(initial)))
    return sum(weights)


def lag_covariances(size, initial, transition, emission):
    means = tuple(row[1] for row in emission)
    mean = sum(weight * value for weight, value in zip(initial, means))
    centered = tuple(value - mean for value in means)
    future = centered
    covariances = [mean * (1 - mean)]
    for _ in range(1, size):
        future = tuple(sum(p * h for p, h in zip(row, future))
                       for row in transition)
        covariances.append(sum(p * h * v for p, h, v
                               in zip(initial, centered, future)))
    return mean, covariances


def block_check(observed, width):
    n = len(observed)
    k = n // width
    windows = tuple(Q(sum(observed[i:i + width]), width)
                    for i in range(n - width + 1))
    mean = sum(windows) / len(windows)
    estimated_variance = width * sum((value - mean) ** 2 for value in windows) / len(windows)
    if len(windows) ** k <= 4096:
        draws = tuple(sum(values) / k for values in product(windows, repeat=k))
        assert sum(draws) / len(draws) == mean
        assert k * width * sum((value - mean) ** 2 for value in draws) / len(draws) == estimated_variance
        return 1
    return 0


def run():
    models = (
        ((Q(1, 2), Q(1, 2)), ((Q(3, 4), Q(1, 4)), (Q(1, 4), Q(3, 4))),
         ((Q(7, 8), Q(1, 8)), (Q(5, 8), Q(3, 8)))),
        ((Q(3, 4), Q(1, 4)), ((Q(9, 10), Q(1, 10)), (Q(3, 10), Q(7, 10))),
         ((Q(1, 3), Q(2, 3)), (Q(4, 5), Q(1, 5)))),
        ((Q(1, 2), Q(1, 2)), ((Q(1, 8), Q(7, 8)), (Q(7, 8), Q(1, 8))),
         ((Q(2, 3), Q(1, 3)), (Q(1, 10), Q(9, 10)))),
        ((Q(1, 3),) * 3, ((Q(1, 6), Q(2, 3), Q(1, 6)),
                         (Q(1, 6), Q(1, 6), Q(2, 3)),
                         (Q(2, 3), Q(1, 6), Q(1, 6))),
         ((Q(1, 2), Q(1, 2)), (Q(1), Q(0)), (Q(0), Q(1)))),
    )
    covariance_checks = 0
    bootstrap_checks = 0
    for initial, transition, emission in models:
        for n in range(1, 8):
            distribution = {pattern: forward_mass(pattern, initial, transition, emission)
                            for pattern in sequences(n)}
            assert sum(distribution.values()) == 1
            mean, gamma = lag_covariances(n, initial, transition, emission)
            for lag in range(n):
                empirical = sum(p * (pattern[0] - mean) * (pattern[lag] - mean)
                                for pattern, p in distribution.items())
                assert empirical == gamma[lag]
                covariance_checks += 1
            assert sum(p * (sum(pattern) - n * mean) ** 2 for pattern, p in distribution.items()) == (
                n * gamma[0] + 2 * sum((n - lag) * gamma[lag] for lag in range(1, n))
            )
    for n in range(1, 7):
        for observed in sequences(n):
            for width in range(1, n + 1):
                bootstrap_checks += block_check(observed, width)
    _, gamma = lag_covariances(13, *models[0])
    assert gamma[0] == Q(3, 16)
    assert all(gamma[j] == Q(1, 64 * 2 ** j) for j in range(1, len(gamma)))
    assert gamma[0] + 2 * Q(1, 64) == Q(7, 32)
    print(f"{covariance_checks} exact lag covariances; {bootstrap_checks} exhaustive bootstrap laws")


if __name__ == "__main__":
    run()
