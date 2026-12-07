"""Check cached screening against forward-backward and exact path enumeration."""

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import product
from math import prod

from certificate import SeedStatistics, log_enclosure, screened_seed
from verify import path_weights


def forward_backward(obs, rows, anchors):
    emission = [tuple(rows[3 + s][symbol] if anchors.get(t, s) == s else 0
                      for s in range(2)) for t, symbol in enumerate(obs)]
    forward = [tuple(rows[0][s] * emission[0][s] for s in range(2))]
    for emit in emission[1:]:
        previous = forward[-1]
        forward.append(tuple(emit[s] * sum(previous[r] * rows[1 + r][s] for r in range(2))
                             for s in range(2)))
    mass = sum(forward[-1])
    if mass == 0:
        raise ValueError("No feasible path")
    backward = [(Q(1), Q(1))]
    for emit in reversed(emission[1:]):
        right = backward[-1]
        backward.append(tuple(sum(rows[1 + r][s] * emit[s] * right[s] for s in range(2))
                              for r in range(2)))
    backward.reverse()
    counts = Counter()
    for t in range(len(obs)):
        for s in range(2):
            state_mass = forward[t][s] * backward[t][s] / mass
            counts[3 + s, obs[t]] += state_mass
            if t == 0:
                counts[0, s] = state_mass
            else:
                for r in range(2):
                    counts[1 + r, s] += (
                        forward[t - 1][r] * rows[1 + r][s] * emission[t][s] * backward[t][s] / mass
                    )
    return mass, counts


def cache(data, rows):
    unconstrained, constrained = Counter(), Counter()
    masses = []
    for observation, anchors in data:
        baseline, ordinary = forward_backward(observation, rows, {})
        restricted, annotated = forward_backward(observation, rows, anchors)
        masses.append(restricted / baseline)
        unconstrained.update(ordinary)
        constrained.update(annotated)
        paths = path_weights(observation, rows)
        for check_mass, expected, condition in ((baseline, ordinary, {}),
                                                 (restricted, annotated, anchors)):
            reference = Counter()
            weights = [(mass, visits) for path, (mass, visits) in paths.items()
                       if all(path[i] == state for i, state in condition.items())]
            assert sum(mass for mass, _ in weights) == check_mass
            for mass, visits in weights:
                for entry, value in visits.items():
                    reference[entry] += mass * value / check_mass
            assert reference == expected
    def to_rows(counts):
        return tuple(tuple(counts[r, k] for k in range(len(row))) for r, row in enumerate(rows))
    return SeedStatistics(to_rows(unconstrained), to_rows(constrained), tuple(masses))


def observed_likelihood(data, rows):
    return prod(forward_backward(obs, rows, {})[0] for obs, _ in data)


def decimal(value):
    return Decimal(value.numerator) / Decimal(value.denominator)


def main():
    rows = ((Q(1, 2), Q(1, 2)), (Q(2, 3), Q(1, 3)), (Q(1, 4), Q(3, 4)),
            (Q(1, 10), Q(9, 10)), (Q(9, 10), Q(1, 10)))
    weights = (Q(2, 3), Q(1), Q(3, 2), Q(2), Q(7, 3))
    data = [((0, 1, 1, 0), {1: 0}), ((1, 0, 1), {}), ((0, 0), {0: 1, 1: 1})]
    stats = cache(data, rows)
    for eta in (Q(0), Q(1, 4), Q(1, 2), Q(1)):
        candidate, (lo, hi) = screened_seed(rows, stats, eta, weights)
        assert all(min(row) > 0 and sum(row) == 1 for row in candidate)
        assert lo <= hi
        ratio = observed_likelihood(data, candidate) / observed_likelihood(data, rows)
        with localcontext() as ctx:
            ctx.prec = 100
            assert decimal(lo) <= decimal(ratio).ln()
        if lo >= 0:
            assert ratio >= 1
    reference = tuple((Q(n, 10), 1 - Q(n, 10)) for n in (5, 9, 5, 5, 7))
    partial = [((1, 0), {0: 0}), ((1, 1, 1), {0: 1})]
    available = cache(partial, reference)
    ordinary, _ = screened_seed(reference, available, Q(0), (Q(1),) * 5)
    annotated, (minimum_gain, _) = screened_seed(reference, available, Q(1, 2), (Q(1),) * 5)
    assert minimum_gain > 1
    assert observed_likelihood(partial, annotated) > Q(101, 100) * observed_likelihood(partial, ordinary)
    hard = SeedStatistics(((Q(1, 10), Q(9, 10)),), ((Q(1), Q(0)),), (Q(1, 10),))
    candidate, (_, upper) = screened_seed((rows[0],), hard, Q(1), (Q(1),))
    assert candidate == ((Q(3, 4), Q(1, 4)),) and upper < 0
    assert candidate[0][0] * Q(1, 10) + candidate[0][1] * Q(9, 10) == Q(3, 10)
    with localcontext() as ctx:
        ctx.prec = 100
        for exponent, ratio in product((-101, -1, 0, 1, 101), (Q(2, 3), Q(1), Q(7, 3))):
            value = Q(2) ** exponent * ratio
            lo, hi = log_enclosure(value)
            assert decimal(lo) <= decimal(value).ln() <= decimal(hi)
    zero = SeedStatistics(stats.unconstrained, stats.constrained, (Q(0),))
    try:
        screened_seed(rows, zero, Q(1), weights)
    except ValueError:
        pass
    else:
        raise AssertionError("Expected a zero-mass conditioning event to be rejected")
    print("Independent counts and rigorous certificate checks passed.")


if __name__ == "__main__":
    main()
