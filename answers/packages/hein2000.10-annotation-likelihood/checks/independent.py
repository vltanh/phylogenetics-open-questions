"""Exact matrix-power checks on a three-state synthetic model."""

from fractions import Fraction as Q
from itertools import product


def multiply(a, b):
    return tuple(tuple(sum(x * y for x, y in zip(row, column))
                       for column in zip(*b)) for row in a)


def projection_spectrum(u, v, t):
    modes = (
        ((1, 1, 1), Q(1)),
        ((1, -1, 0), Q(1, 2)),
        ((1, 1, -2), Q(1, 3)),
    )
    return sum(decay ** t * sum(x * y for x, y in zip(w, u)) *
               sum(x * y for x, y in zip(w, v)) / (3 * sum(x * x for x in w))
               for w, decay in modes)


def check():
    transition = tuple(tuple(Q(z, 36) for z in row)
                       for row in ((23, 5, 8), (5, 23, 8), (8, 8, 20)))
    powers = [tuple(tuple(Q(i == j) for j in range(3)) for i in range(3))]
    for _ in range(4):
        powers.append(multiply(powers[-1], transition))
    emission = ((Q(1), Q(0), Q(1, 3)), (Q(0), Q(1), Q(2, 3)))
    other = ((Q(3, 4), Q(0), Q(1, 2)), (Q(1, 4), Q(1), Q(1, 2)))
    prior = {1: Q(2, 5), 4: Q(3, 5)}
    alternative = {1: (Q(1, 4), Q(3, 4)), 4: (Q(4, 5), Q(1, 5))}
    null = (Q(1, 3), Q(2, 3))
    expected = Q(0)
    lowered = False
    for x in range(2):
        likelihood = sum(prior[t] * alternative[t][x] for t in prior)
        joint = [[Q(0) for _ in other] for _ in emission]
        for (i, u), (j, v) in product(enumerate(emission), enumerate(other)):
            f = sum(u) / 3
            g = sum(v) / 3
            total = Q(0)
            for t in prior:
                for s in range(t + 1):
                    left = [sum(p * label for p, label in zip(row, u)) for row in powers[s]]
                    right = [sum(p * label for p, label in zip(row, v)) for row in powers[t - s]]
                    assert sum(a * b for a, b in zip(left, right)) / 3 == projection_spectrum(u, v, t)
                total += prior[t] * alternative[t][x] * projection_spectrum(u, v, t)
            joint[i][j] = total / likelihood
            correction = joint[i][j] / (f * g)
            lowered |= correction < 1
            bayes_factor = total / (null[x] * f * g)
            assert bayes_factor == (likelihood / null[x]) * correction
            expected += null[x] * f * g * bayes_factor
        assert [sum(row) for row in joint] == [sum(row) / 3 for row in emission]
        assert [sum(col) for col in zip(*joint)] == [sum(row) / 3 for row in other]
    assert lowered
    assert expected == 1


if __name__ == "__main__":
    check()
    print("Synthetic matrix powers agree with the spectral mixture and exact calibration")
