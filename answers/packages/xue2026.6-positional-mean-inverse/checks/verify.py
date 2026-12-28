#!/usr/bin/env python3
"""Synthetic independent checks for trace means, inversion, and certificates."""

from fractions import Fraction as Q
from math import exp, expm1
from itertools import combinations, product
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from positional_inverse import (
    choose_direction, empirical_means, evaluate, forward_mean_map, invert_means,
    invert_samples, points, prefix_decode,
)


def convolution_cut(left, right, size):
    result = [Q(0)] * size
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            if i + j >= size:
                break
            result[i + j] += x*y
    return result


def independent_means(word, p, beta, c, attenuation, size, reverse):
    q = 1 - beta / (1 + c)
    family = [q] + [beta / (1 + c)**2 * (c / (1 + c))**(j - 1)
                    for j in range(1, size)]
    weights = [Q(1)] + [Q(0)] * (size - 1)
    if reverse:
        word = word[::-1]
        weights = [c**j / (1 + c)**(j+1) for j in range(size)]
    answer = [Q(0)] * size
    for bit in word:
        for i, value in enumerate(weights):
            answer[i] += attenuation * (bit - p) * value
        weights = convolution_cut(weights, family, size)
    return answer


def check_family():
    p, u = Q(1, 3), Q(1, 4)
    for beta, c in ((Q(1, 2), Q(1, 2)), (Q(1), Q(1)), (Q(2), Q(2))):
        for word in ((0,), (1, 1), (1, 0, 1), (0, 1, 1, 0, 1)):
            for reverse in (False, True):
                means = independent_means(word, p, beta, c, u, 160, reverse)
                verify = invert_means(means, len(word), float(beta), float(c), float(u),
                                      float(p), 1e-9, 1e-8, reverse)
                assert verify.certified == word
                assert all(abs(x - y) < e for x, y, e in
                           zip(word, verify.estimates, verify.error_bounds))


def check_large_and_perturbed():
    generator = random.Random(671)
    cases = 0
    for length, lam, mu in ((8, .075, .05), (20, .075, .05), (48, .075, .05),
                            (64, .075, .05), (256, .05/256, .045/256),
                            (512, .016/512, .016/512)):
        delta = lam - mu
        beta = exp(delta)
        c = lam * expm1(delta) / delta if delta else lam
        p = .37
        radius = beta / (1 + 2*c)
        nodes = points(length, c)
        for _ in range(10):
            word = tuple(generator.randrange(2) for i in range(length))
            centered = tuple(bit - p for bit in word)
            for reverse in (False, True):
                coefficients = centered[::-1] if reverse else centered
                samples = []
                for z in nodes:
                    assert abs(abs(z) - 1) < 1e-12
                    w = 1 + beta * (z - 1) / (1 + c * (1 - z))
                    perturbation = (generator.random() - .5 + 1j*(generator.random() - .5))*1e-10
                    samples.append(evaluate(coefficients, w) + perturbation)
                result = invert_samples(samples, length, radius, p, 1e-10, 5e-6)
                target = word[::-1] if reverse else word
                assert all(abs(x - y) <= e for x, y, e in
                           zip(target, result.estimates, result.error_bounds))
                assert result.certified == target
                cases += 1
    return cases


def exact_feasible(matrix, lower, upper, bounds):
    """Tiny exact verifier: every nonempty bounded polytope has a vertex."""
    n = len(bounds)
    fixed = {i: Q(low) for i, (low, high) in enumerate(bounds) if low == high}
    free = [i for i in range(n) if i not in fixed]
    rows = []
    for j, (low, high) in enumerate(bounds):
        if j in free:
            axis = tuple(Q(i == j) for i in free)
            rows.extend(((axis, Q(high)), (tuple(-x for x in axis), Q(-low))))
    for row, low, high in zip(matrix, lower, upper):
        baseline = sum(row[i] * v for i, v in fixed.items())
        remaining = tuple(row[i] for i in free)
        rows.extend(((remaining, high-baseline),
                     (tuple(-x for x in remaining), baseline-low)))
    for active in combinations(rows, len(free)):
        equations = [list(a) + [b] for a, b in active]
        for j in range(len(free)):
            pivot = next((i for i in range(j, len(free)) if equations[i][j]), None)
            if pivot is None:
                break
            equations[j], equations[pivot] = equations[pivot], equations[j]
            scale = equations[j][j]
            equations[j] = [x / scale for x in equations[j]]
            for i, row in enumerate(equations):
                if i != j:
                    equations[i] = [x - row[j] * y for x, y in zip(row, equations[j])]
        else:
            vertex = [row[-1] for row in equations]
            if all(sum(a*x for a, x in zip(row, vertex)) <= b for row, b in rows):
                return True
    return False


def check_prefix():
    p, u = Q(1, 3), Q(1, 4)
    for beta, c in ((Q(1, 2), Q(1, 2)), (Q(1), Q(1)), (Q(2), Q(2))):
        matrix = forward_mean_map(3, 9, beta, c, u)
        for word in product((0, 1), repeat=3):
            means = independent_means(word, p, beta, c, u, 9, False)
            assert tuple(means) == tuple(sum(a*(bit-p) for a, bit in zip(row, word))
                                         for row in matrix)
            errors = tuple(Q((-1)**j, 10**10) for j in range(len(means)))
            observed = tuple(a+b for a, b in zip(means, errors))
            assert prefix_decode(matrix, observed, p, Q(1, 10**8), exact_feasible) == word


if __name__ == "__main__":
    forward, reverse = empirical_means([(1, 0, 0), (0, 1), ()], .5, 3)
    assert forward == (0, 0, -1/6) and reverse == (0, -1/3, 1/6)
    full = invert_samples([0, -1], 2, 1, .5, 0, 1e-9)
    uncertain = invert_samples([0, -1], 2, 1, .5, .6, 1e-9)
    assert choose_direction(uncertain, full).certified == (0, 1)
    check_family()
    check_prefix()
    print(f"PASS: {check_large_and_perturbed()} perturbed inversions through length 512 "
          "plus 24 founder-law inversions and 24 exact prefix LP decodings")
