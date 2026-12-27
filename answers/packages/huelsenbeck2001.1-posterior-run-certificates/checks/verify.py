"""Deterministic rational checks and one seeded, small joint-state example."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from certificate import (
    classify,
    envelope_proposal,
    mark_threshold,
    radius_squared,
    record_independent_update,
)


def check_marking_and_envelope():
    weights = [F(1, 4), F(1, 2), F(3, 4), F(1)]
    z = sum(weights) / len(weights)
    for x, y in product(weights, repeat=2):
        mark = mark_threshold(y, 1)
        accept = min(1, y / x)
        assert mark <= accept
        assert mark / len(weights) == z * y / sum(weights)
        assert x * min(1, y / x) == y * min(1, x / y)

    bounds = [F(1), F(1, 100)]
    mass = [F(1, 100), F(99, 100)]
    envelope, group = envelope_proposal(mass, bounds)
    assert envelope == F(199, 10_000)
    assert all(p * b / r == envelope for p, b, r in zip(mass, bounds, group, strict=True))
    for num in range(1, 128):
        r = [F(num, 128), F(128 - num, 128)]
        assert max(p * b / a for p, b, a in zip(mass, bounds, r, strict=True)) >= envelope


def check_checkpoint():
    delta, family = F(1, 20), 3
    for j in range(20):
        m, r2 = radius_squared(2**j + (2**j - 1), family, delta)
        b = int(r2 * 2 * m)
        requirement = 2 * family * (j + 1) * (j + 2) / delta
        assert m == 2**j
        assert 2 ** (b - 1) < requirement <= 2**b
    assert classify(F(1, 2), F(1, 2), F(1, 100), F(1, 10)) == "within tolerance"
    assert classify(F(0), F(1, 2), F(1, 100), F(2, 5)) == "inconclusive"
    assert classify(F(0), F(1, 2), F(1, 100), F(1, 10)) == "outside tolerance"


def mode_kernel(q, eta):
    inside = [(1 - eta) / 2, (1 - eta) / 2, eta]
    back = (1 - q) * eta / (2 * q)
    return [inside, inside, [back, back, 1 - 2 * back]]


def check_hidden_mode():
    eta = F(1, 100)
    records = list(product(range(2), repeat=5))
    for q in (F(1, 20), F(3, 5)):
        target = [(1 - q) / 2, (1 - q) / 2, q]
        kernel = mode_kernel(q, eta)
        for x, row in enumerate(kernel):
            assert sum(row) == 1 and min(row) > 0
            for y in range(3):
                assert target[x] * row[y] == target[y] * kernel[y][x]
        observed = []
        for record in records:
            state, probability = 0, F(1)
            for new in record:
                probability *= kernel[state][new]
                state = new
            observed.append(probability)
        assert all(p == ((1 - eta) / 2) ** 5 for p in observed)
        assert sum(observed) == (1 - eta) ** 5


def verify_example():
    # Synthetic topology × branch-bin state space. The other kernel is identity.
    rng = Random(6270)
    states = [("A", F(1, 4)), ("A", F(3, 4)), ("B", F(1, 2)), ("C", F(1))]
    marked, all_steps, current = [], Counter(), 0
    for _ in range(20_000):
        if rng.randrange(2) == 0:
            proposed = rng.randrange(len(states))
            accepted, mark = record_independent_update(states[current][1], states[proposed][1], 1, rng)
            if accepted:
                current = proposed
            if mark:
                assert accepted
                marked.append(states[current][0])
        all_steps[states[current][0]] += 1
    m, r2 = radius_squared(len(marked), 3, F(1, 20))
    counts = Counter(marked[:m])
    for label in ("A", "B", "C"):
        assert classify(F(all_steps[label], 20_000), F(counts[label], m), r2,
                        F(1, 10)) == "within tolerance"
    assert classify(F(0), F(counts["C"], m), r2, F(1, 10)) == "outside tolerance"
    print(f"Seeded example used {len(marked)} marks; checkpoint {m} certifies all three empirical probabilities.")
    print("At the same checkpoint the reported zero for C is outside tolerance.")


if __name__ == "__main__":
    check_marking_and_envelope()
    check_checkpoint()
    check_hidden_mode()
    verify_example()
    print("All exact checks passed.")
