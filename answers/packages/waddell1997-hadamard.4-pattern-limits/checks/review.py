#!/usr/bin/env python3
"""Check rational multichain limits, stationary marginals and refresh lag moments."""

from fractions import Fraction as Q

from class_patterns import class_patterns


# State 0 branches once to one of two closed classes. State 5 is unreachable.
# The classes each have uniform stationary weights. The first alternates and
# the second draws independently, so they have different lag moments.
def check_multiple_classes():
    transition = [
        [0, Q(1, 3), 0, Q(2, 3), 0, 0],
        [0, 0, 1, 0, 0, 0],
        [0, 1, 0, 0, 0, 0],
        [0, 0, 0, Q(1, 2), Q(1, 2), 0],
        [0, 0, 0, Q(1, 2), Q(1, 2), 0],
        [0, 0, 0, 0, 0, 1],
    ]
    alpha = [1, 0, 0, 0, 0, 0]
    g = [Q(1, 4), 0, 1, 0, 1, 1]
    emissions = [[1 - p, p] for p in g]
    assert class_patterns(transition, alpha, emissions) == {
        (1, 2): (Q(1, 2), Q(1, 2)),
        (3, 4): (Q(1, 2), Q(1, 2)),
    }
    moments = []
    for states in ((1, 2), (3, 4)):
        both = sum(
            Q(1, 2) * g[x] * transition[x][y] * g[y]
            for x in states
            for y in states
        )
        moments.append(both - Q(1, 4))
    assert moments == [-Q(1, 4), 0]

    # With different stationary emission averages both limits have positive
    # entry probability, even though the expected limit can equal a target.
    emissions[3] = [1, 0]
    emissions[4] = [1, 0]
    result = class_patterns(transition, alpha, emissions)
    assert result == {(1, 2): (Q(1, 2), Q(1, 2)), (3, 4): (1, 0)}
    assert Q(1, 3) * result[1, 2][1] + Q(2, 3) * result[3, 4][1] == Q(1, 6)


def check_refresh():
    pi = (Q(1, 6), Q(1, 3), Q(1, 2))
    g = (Q(1, 5), Q(1, 2), Q(4, 5))
    mean = sum(w * value for w, value in zip(pi, g))
    variance = sum(w * (value - mean)**2 for w, value in zip(pi, g))
    labels = range(len(pi))
    for rho in (0, Q(2, 7), 1):
        step = [[(1 - rho) * (i == j) + rho * pi[j] for j in labels] for i in labels]
        assert tuple(sum(pi[i] * step[i][j] for i in labels) for j in labels) == pi
        live = [[int(i == j) for j in labels] for i in labels]
        for lag in range(1, 15):
            live = [
                [sum(row[k] * step[k][j] for k in labels) for j in labels]
                for row in live
            ]
            retention = (1 - rho)**lag
            assert live == [
                [retention * (i == j) + (1 - retention) * pi[j] for j in labels]
                for i in labels
            ]
            joint = sum(pi[i] * g[i] * live[i][j] * g[j] for i in labels for j in labels)
            assert joint - mean**2 == retention * variance


if __name__ == "__main__":
    check_multiple_classes()
    check_refresh()
    print("Exact multichain and stationary refresh replay passed")
