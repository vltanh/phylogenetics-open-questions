"""Rational group-noise, Fisher contraction, and posterior checks."""

from fractions import Fraction as F
from itertools import product
from math import prod, sqrt
from random import Random

from information import (certify_envelopes, information, pattern_classes,
                         pattern_probability, prior_scale, truncated_mean)


QUARTET = ((0, 4), (1, 4), (2, 5), (3, 5), (4, 5))
QUINTET = ((0, 5), (1, 5), (2, 6), (3, 7), (4, 7), (5, 6), (6, 7))


def side(edges, skipped, leaves):
    reached = {edges[skipped][1]}
    queue = list(reached)
    while queue:
        node = queue.pop()
        for e, (a, b) in enumerate(edges):
            if e == skipped:
                continue
            if a == node and b not in reached:
                reached.add(b)
                queue.append(b)
            if b == node and a not in reached:
                reached.add(a)
                queue.append(a)
    return reached & set(range(leaves))


def law_and_derivative(edges, fidelity, leaves, pattern, direction):
    probability = pattern_probability(edges, fidelity, leaves, pattern)
    gradient = F(0)
    for e, weight in enumerate(direction):
        if weight == 0:
            continue
        plus = fidelity[:e] + (F(1),) + fidelity[e + 1:]
        minus = fidelity[:e] + (F(0),) + fidelity[e + 1:]
        slope = (pattern_probability(edges, plus, leaves, pattern)
                 - pattern_probability(edges, minus, leaves, pattern))
        gradient -= F(4, 3) * weight * fidelity[e] * slope
    return probability, gradient


def check_channel():
    rng = Random(32601)
    equalities = comparisons = 0
    for edges, leaves in [(QUARTET, 4), (QUINTET, 5)]:
        for case in range(7):
            fidelity = tuple(F(rng.randint(2, 5), 7) for _ in edges)
            noise = F(case + 2, 10)
            direction = [F(rng.randint(-4, 4), 3) for _ in edges]
            for changed in range(len(edges)):
                components = side(edges, changed, leaves)
                after = fidelity[:changed] + (fidelity[changed] * noise,) + fidelity[changed + 1:]
                cache = {}
                old_info, new_info = F(0), F(0)
                for pattern, count in pattern_classes(leaves):
                    def before(p):
                        if p not in cache:
                            cache[p] = law_and_derivative(edges, fidelity, leaves, p, direction)
                        return cache[p]
                    expected = [F(0), F(0)]
                    for shift in range(4):
                        transformed = tuple(x ^ shift if i in components else x
                                            for i, x in enumerate(pattern))
                        mass = (1 - noise) / 4 + (noise if shift == 0 else 0)
                        for i, value in enumerate(before(transformed)):
                            expected[i] += mass * value
                    p, dp = law_and_derivative(edges, after, leaves, pattern, direction)
                    assert (p, dp) == tuple(expected)
                    q, dq = before(pattern)
                    old_info += count * dq * dq / q
                    new_info += count * dp * dp / p
                    equalities += 2
                assert 0 <= new_info <= old_info
                comparisons += 1
    print(f"{equalities:,} exact split-noise distribution and derivative identities; "
          f"{comparisons} directional Fisher contractions")


def check_envelope():
    boxes = [(F(1, 3), F(1, 2))] * 4 + [(F(1, 4), F(1))]
    (_, maximum, location), = certify_envelopes(QUARTET, boxes, 4, [4])
    assert maximum == F(376708, 336765)
    assert maximum == information(QUARTET, location, 4, 4)
    assert all(information(QUARTET, v, 4, 4) <= maximum
               for v in product(*(tuple(pair) for pair in boxes)))
    for branches in [(F(1, 2),) * 5, (F(2, 5),) * 4 + (F(4, 5),)]:
        assert information(QUARTET, branches, 4, 4) < maximum
    s1 = prior_scale(100, 1, float(maximum), 0.1, 2 / 3)
    s2 = prior_scale(100, 2, float(maximum), 0.1, 2 / 3)
    assert 0 < truncated_mean(s2, 1) < truncated_mean(s1, 1) <= s1
    moved = information(QUARTET, (F(1, 3),) * 4 + (F(1),), 4, 4)
    print(f"Quartet envelopes at short and long pendant settings: {maximum}, {moved}")


def check_posterior():
    # Three competing positive three-symbol laws with a shared collapsed point.
    # The scalar parameter law below is discrete to make integration rational.
    priors = (F(1, 6), F(1, 3), F(1, 2))
    p0 = (F(1, 3),) * 3
    contrasts = ((1, -1, 0), (0, 1, -1), (-1, 0, 1))
    envelope = F(8)
    cases = 0
    for n in range(1, 8):
        for scale in (F(1, 60), F(1, 20), F(1, 8)):
            outcomes = list(product(range(3), repeat=n))
            masses = (F(0), scale / 2, scale)
            mean = sum(masses) / len(masses)
            expectation, delta = F(0), F(0)
            for sample in outcomes:
                null = prod(p0[x] for x in sample)
                predictives = [
                    sum(prod(p0[x] + t * c[x] for x in sample) for t in masses) / len(masses)
                    for c in contrasts
                ]
                mixture = sum(w * p for w, p in zip(priors, predictives))
                expectation += null * sum(
                    abs(w * p / mixture - w) for w, p in zip(priors, predictives)
                ) / 2
                delta += sum(w * abs(p - null) for w, p in zip(priors, predictives)) / 2
            assert expectation <= 3 * delta
            assert float(delta) <= sqrt(n * float(envelope)) * float(mean) / 2
            cases += 1
    print(f"{cases} exact finite null posterior expectation cases")


if __name__ == "__main__":
    check_channel()
    check_envelope()
    check_posterior()
