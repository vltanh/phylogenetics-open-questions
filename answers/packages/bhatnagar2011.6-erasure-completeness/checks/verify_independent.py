"""Exercise finite erasure simulation and grid surveys with rational channels."""

from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random

from verify import erasure_garbling, retention


def posterior_cost(matrix, prior):
    cost = Q(0)
    information = Q(0)
    for signal in zip(*matrix):
        p = sum(p * x for p, x in zip(prior, signal))
        if p:
            ratios = [x / p for x in signal]
            cost += p * (1 - min(ratios))
            information += p * sum(m * (r - 1) ** 2 for m, r in zip(prior, ratios))
    return cost, information


def channel_product(left, right):
    return [tuple(a * b for a in row_a for b in row_b)
            for row_a, row_b in zip(left, right, strict=True)]


def check_channels():
    rng = Random(1359)
    prior = (Q(1, 3), Q(1, 2), Q(1, 6))
    for n in range(24):
        rows = []
        for _ in prior:
            values = [rng.randrange(5) for _ in range(4)] + [0]
            rows.append(tuple(Q(z, sum(values)) for z in values) if any(values) else (1, 0, 0, 0, 0))
        # The last output is never observed, including under the mixture law.
        cost, info = posterior_cost(rows, prior)
        assert cost == retention(rows)
        for keep in (cost, (1 + cost) / 2, Q(1)):
            erased, retained = erasure_garbling(rows, keep)
            weights = tuple(keep * a + (1 - keep) * b
                            for row in retained for a, b in zip(row, erased, strict=True))
            assert weights == tuple(z for row in rows for z in row)
        if cost:
            try:
                erasure_garbling(rows, cost / 2)
            except ValueError:
                pass
            else:
                raise AssertionError("Retention below the common-row bound must fail")
        other = [tuple(int((i * (n + 1)) % 3 == j) for j in range(3)) for i in range(3)]
        _, other_info = posterior_cost(other, prior)
        _, joint_info = posterior_cost(channel_product(rows, other), prior)
        m = min(prior)
        assert joint_info <= info + other_info + (5 / m + 2 / m**2) * info * other_info


def binary_grid(channel, prior, size):
    approximation = [[Q(0)] * (size + 1) for _ in range(2)]
    for column in zip(*channel):
        mass = sum(z * p for z, p in zip(column, prior))
        if not mass:
            continue
        coordinate = column[0] * prior[0] / mass
        left = int(coordinate * size)
        fraction = coordinate * size - left
        for i, conditional in [(left, 1 - fraction), (left + 1, fraction)]:
            if not conditional:
                continue
            c = Q(i, size)
            for state, posterior in enumerate([c, 1 - c]):
                approximation[state][i] += mass * conditional * posterior / prior[state]
    return approximation


def check_binary_grid():
    prior = (Q(2, 3), Q(1, 3))
    kernel = [(Q(1, 2), Q(1, 2)), (Q(1), Q(0))]
    grid = [[Q(0)] * 7 for _ in range(2)]
    grid[0][6] = grid[1][0] = 1
    for _ in range(5):
        child = [tuple(sum(p * v for p, v in zip(row, signal)) for signal in zip(*grid))
                 for row in kernel]
        grid = binary_grid(channel_product(child, child), prior, 6)
        assert all(sum(row) == 1 for row in grid)
    assert Q(168, 1000) < retention(grid) < Q(17, 100)
    assert posterior_cost(grid, prior)[0] == retention(grid)


def check_correlated_cutset():
    # A common latent bit gives dependent cutset spins even though each erasure coin is independent.
    states = {(0, 0, 0): Q(4, 7), (1, 1, 1): Q(2, 7), (0, 1, 0): Q(1, 7)}
    experiments = [
        [(Q(2, 3), Q(1, 3)), (Q(1, 3), Q(2, 3))],
        [(Q(1), Q(0)), (Q(3, 4), Q(1, 4))],
        [(Q(1, 2), Q(1, 4), Q(1, 4)), (Q(1, 4), Q(1, 2), Q(1, 4))],
    ]
    s = Q(1, 2)
    garblings = [erasure_garbling(e, s) for e in experiments]
    joint_erased = {}
    for labels, p in states.items():
        for kept in product((False, True), repeat=3):
            marks = tuple(spin if keep else None for spin, keep in zip(labels, kept))
            joint_erased[marks] = joint_erased.get(marks, 0) + p * prod(
                s if keep else 1 - s for keep in kept
            )
    assert sum(joint_erased.values()) == 1
    for observed in product(range(2), range(2), range(3)):
        expected = sum(p * prod(W[x][y] for W, x, y in zip(experiments, labels, observed))
                       for labels, p in states.items())
        simulated = sum(p * prod((erased if x is None else retained[x])[y]
                                 for (erased, retained), x, y in zip(garblings, marks, observed))
                        for marks, p in joint_erased.items())
        assert expected == simulated


if __name__ == "__main__":
    check_channels()
    check_binary_grid()
    check_correlated_cutset()
    print("PASS: rational retention endpoints, heterogeneous cutsets, quadratic bound and grid certificate")
