"""Exact particle-law checks on a two-rank poset with two routes to a state."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb, exp, factorial, prod

# Each arc names the destination, proposal probability, and corrected weight.
STAGES = (
    (((0, F(1, 2), 2), (1, F(1, 2), 1)),),
    (((0, F(1, 3), 0), (1, F(2, 3), 1)),
     ((0, F(1, 2), 1), (1, F(1, 2), 2))),
)
TEST = (F(-1), F(1, 2))


def paths_from(values, stage):
    total = sum(values)
    if not total:
        return []
    return [
        (target, mass * probability / total, weight)
        for mass, row in zip(values, stage)
        for target, probability, weight in row if mass
    ]


def propagate(values, stage, particles):
    pairs = paths_from(values, stage)
    total = sum(values)
    if not total:
        yield (F(0), F(0)), F(1)
        return
    for assignment in combinations_with_replacement(range(len(pairs)), particles):
        counts = [assignment.count(i) for i in range(len(pairs))]
        multiplicity = factorial(particles) // prod(factorial(c) for c in counts)
        probability = multiplicity * prod(pair[1]**c for pair, c in zip(pairs, counts))
        masses = [F(0), F(0)]
        for (destination, _, weight), count in zip(pairs, counts):
            masses[destination] += total * count * weight / particles
        yield tuple(masses), probability


def law(stages, particles):
    previous = {(F(1),): F(1)}
    for stage in stages:
        current = defaultdict(F)
        for mass, probability in previous.items():
            for outcome, chance in propagate(mass, stage, particles):
                current[outcome] += probability * chance
        assert sum(current.values()) == 1
        previous = current
    return previous


def backward(test, stage):
    return tuple(sum(p * w * test[j] for j, p, w in row) for row in stage)


def conditional_variance(masses, stage, test):
    total = sum(masses)
    events = paths_from(masses, stage)
    mean = sum(p * w * test[j] for j, p, w in events)
    return total**2 * (sum(p * (w * test[j])**2 for j, p, w in events) - mean**2)


def dot(left, right):
    return sum(x * y for x, y in zip(left, right))


def check():
    middle_test = backward(TEST, STAGES[1])
    target, = backward(middle_test, STAGES[0])
    gamma_one, = backward(backward((1, 1), STAGES[1]), STAGES[0])
    exact_middle = (F(1), F(1, 2))
    variance = conditional_variance((F(1),), STAGES[0], middle_test)
    variance += conditional_variance(exact_middle, STAGES[1], TEST)
    assert target == F(1, 3)
    assert gamma_one == F(17, 12)
    assert variance == 1
    for k in range(1, 10):
        final_law = law(STAGES, k)
        assert sum(p * dot(a, TEST) for a, p in final_law.items()) == target
        extinction_mass = sum(F(comb(k, j), 2**k) * F(2*j, 3*(k+j))**k for j in range(k+1))
        assert final_law[(F(0), F(0))] == extinction_mass
        assert sum(p * sum(a) for a, p in final_law.items()) == gamma_one
        stage_one_law = law(STAGES[:1], k)
        residual = sum(p * conditional_variance(a, STAGES[1], TEST)
                       for a, p in stage_one_law.items())
        finite_var = sum(p * (dot(a, TEST) - target)**2 for a, p in final_law.items())
        assert k * finite_var == conditional_variance((F(1),), STAGES[0], middle_test) + residual
        for threshold in (F(1, 4), F(1), F(2)):
            exact_tail = sum(p for a, p in final_law.items() if abs(dot(a, TEST) - target) >= threshold)
            assert float(exact_tail) <= 2 * exp(-float(k * threshold**2 / 64))
    print("Exact mean, normalizer, extinction, variance decomposition, and tails checked for K=1,…,9.")


if __name__ == "__main__":
    check()
