"""Rational phase-chain enclosures and synthetic Metropolis checks."""

from fractions import Fraction as F
from itertools import product
from random import Random

from sampler import Edge, Indels, Sampler, State, after, bridge, trajectory_bounds


def phase_weights(exits, rates, time, order):
    """Uniformize a substochastic ordered-phase chain with one absorbing overflow state."""
    bound = max(exits)
    x = bound * time
    assert 0 < x < 1
    vector = [F(1)] + [F(0)] * len(rates)
    weight = F(1)
    partial = vector[-1]
    exponential = F(1)
    for k in range(1, order + 1):
        advanced = [vector[j] * (1 - exits[j] / bound) for j in range(len(vector))]
        for j, rate in enumerate(rates):
            advanced[j + 1] += rate / bound * vector[j]
        vector = advanced
        weight *= x / k
        partial += weight * vector[-1]
        exponential += (-1) ** k * weight
    next_weight = weight * x / (order + 1)
    reverse = exponential + (-1) ** (order + 1) * next_weight
    exp_lower, exp_upper = sorted((exponential, reverse))
    poisson_tail = next_weight / (1 - x / (order + 2))
    return exp_lower * partial, exp_upper * (partial + poisson_tail)


def test_uniformization():
    for exits in ((F(5, 4),) * 3, (F(2), F(5, 4), F(2)), (F(1), F(3), F(2))):
        paths = (F(1, 3), F(2, 5))
        time = F(1, 7)
        lo, hi = phase_weights(exits, paths, time, 100)
        for degree in (0, 4, 20):
            support_lo, support_hi = trajectory_bounds(time, exits, paths[0] * paths[1], degree)
            assert support_lo <= lo <= hi <= support_hi

    lower, upper = trajectory_bounds(1, [0, 0], 2, 6)
    assert lower == upper == 2
    assert isinstance(lower, F) and isinstance(upper, F)


class DeterministicBits:
    def __init__(self, value):
        self.value = value
        self.bytes = 0

    def getrandbits(self, n):
        assert n == 8
        self.bytes += 1
        self.value *= 256
        digit = int(self.value)
        self.value -= digit
        return digit


def test_mh_decisions():
    rate = ((F(3, 4), F(1, 4)), (F(1, 4), F(3, 4)))
    indels = Indels(1, F(1, 2), F(3, 4), True)
    sampler = Sampler([Edge(0, 1, 1, rate, indels)], [F(1, 2)] * 2, 0.5, {1: (0,)}, rho=0.5)
    old_exits = [F(4, 3), F(2)]
    new_exits = [F(2), F(1)]
    old_rate, new_rate = F(2, 9), F(1, 6)
    time = F(1, 5)
    old_lo, old_hi = phase_weights(old_exits, (old_rate,), time, 100)
    new_lo, new_hi = phase_weights(new_exits, (new_rate,), time, 100)
    lower = new_lo / old_hi
    upper = new_hi / old_lo
    assert F(1, 2) < lower <= upper < 1
    for value, should_accept in ((lower - F(1, 10**12), True), (upper + F(1, 10**12), False)):
        sampler.rng = DeterministicBits(value)
        outcome = sampler.accept(1, [(time, old_exits, old_rate)], 1, [(time, new_exits, new_rate)])
        assert outcome is should_accept
        assert sampler.rng.bytes > 1

    rng = Random(53)
    for a, z in product(range(4), repeat=2):
        end = a
        for event in bridge(indels, a, z, 0.5, rng):
            end = after(end, event)
        assert end == z


def test_synthetic_letter_collapse():
    r = ((F(2, 3), F(1, 3)), (F(1, 3), F(2, 3)))
    model = Indels(F(2, 5), F(1, 2), F(3, 4), False)
    arcs = [Edge(a, b, F(1, 4), r, model) for a, b in ((0, 1), (1, 2), (1, 3))]
    sampler = Sampler(arcs, [F(1, 2)] * 2, F(1, 2), {2: (0,), 3: (1,)})
    histories = [(), (), ((1, 1, 1), (-1, 0, 1))]
    words = [(0,), (1,), (0,), (1,)]
    state = State(words, histories)
    collapsed, _, _, factors = sampler.data(1, words, histories, 1)
    expected = [r[0][a] * r[a][0] for a in range(len(r))]
    assert factors == [expected]
    assert collapsed == sum(expected) / 2
    assert sampler.homology(state) == {frozenset({(2, 0)}), frozenset({(3, 0)})}


if __name__ == "__main__":
    test_uniformization()
    test_mh_decisions()
    test_synthetic_letter_collapse()
    print("Rational phase-chain enclosures, strict Metropolis decisions and overlapping synthetic paths passed.")
