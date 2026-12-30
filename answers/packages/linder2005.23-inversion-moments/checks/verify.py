#!/usr/bin/env python3
from collections import defaultdict
from itertools import product
from math import cos, exp, isclose, isinf, log, pi
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from exposure import (concordances, design, estimate, frequencies, invert,
                      length_distribution, model_costs, project, reverse_complement,
                      solve, spectral_estimate)


def expected_checks():
    initial = (3, -5, 6, -2, -1, 4)
    n = len(initial)
    rates = (1, 2, 4)
    ks = frequencies(n, len(rates))
    matrix = design(n, len(rates))
    events = [(start, length, rates[length - 1] / (n * sum(rates)))
              for start in range(n) for length in range(1, len(rates) + 1)]
    expected = [1 - sum(coef * rate for coef, rate in zip(row, rates)) / (n * sum(rates))
                for row in matrix]
    for updates in (1, 2):
        totals = [0j] * len(ks)
        for sequence in product(events, repeat=updates):
            word, prob = initial, 1
            for start, length, probability in sequence:
                word = invert(word, start, length)
                prob *= probability
            for i, value in enumerate(concordances(initial, word, ks, align=False)):
                totals[i] += prob * value
        assert all(abs(value - target ** updates) < 1e-12 for value, target in zip(totals, expected))
    for n in (8, 9, 40, 100):
        eta = (0.031, 0.018, 0.012, 0.007)
        matrix = design(n, len(eta))
        rhs = [sum(x * y for x, y in zip(row, eta)) for row in matrix]
        result = solve(matrix, rhs)
        assert max(abs(x - y) for x, y in zip(result, eta)) < 1e-12
    print("Finite event expectations and frequency inversions passed")


def orientation_ties():
    left = tuple(range(1, 9))
    right = (1, -2, 3, -4, 5, -6, 7, -8)
    ks = frequencies(len(left), 3)
    assert concordances(left, right, ks)[0] == 0
    assert abs(concordances(left, reverse_complement(right), ks, align=False)[1]) > 0.99
    base = estimate(left, right, 3)
    ref, total = spectral_estimate(left, right, 3)
    def representations(word):
        for w in (word, reverse_complement(word)):
            for i in range(len(w)):
                yield w[i:] + w[:i]
    for a, b in product(representations(left), representations(right)):
        observed = estimate(a, b, 3)
        est, count = spectral_estimate(a, b, 3)
        assert abs(count - total) < 1e-10
        assert max(abs(x-y) for x, y in zip(ref, est)) < 1e-10
        assert all(abs(x - y) < 1e-10 for x, y in zip(base, observed))


def evolve(word, exposures, rng):
    n = len(word)
    rate = n * sum(exposures)
    elapsed = rng.expovariate(rate)
    while elapsed < 1:
        length = rng.choices(range(1, len(exposures) + 1), weights=exposures)[0]
        word = invert(word, rng.randrange(n), length)
        elapsed += rng.expovariate(rate)
    return word


def simulated_quartet():
    n = 18000
    rng = random.Random(139)
    root = tuple(range(1, n + 1))
    internal = (0.038, 0.024, 0.011)
    left = root
    right = evolve(root, internal, rng)
    tips = [(0.008, 0.006, 0.004), (0.009, 0.005, 0.002),
            (0.005, 0.009, 0.002), (0.007, 0.004, 0.003)]
    leaves = [evolve(parent, eta, rng) for parent, eta in zip((left, left, right, right), tips)]
    observed = []
    for i, word in enumerate(leaves):
        shift = rng.randrange(n)
        changed = word[shift:] + word[:shift]
        observed.append(reverse_complement(changed) if i % 2 else changed)
    matrix, fourier = {}, {}
    largest_error = 0
    for i in range(4):
        for j in range(i + 1, 4):
            actual = tuple(tips[i][l] + tips[j][l] + (internal[l] if i < 2 <= j else 0)
                           for l in range(3))
            fit = estimate(observed[i], observed[j], 3)
            baseline = estimate(leaves[i], leaves[j], 3)
            assert all(abs(x - y) < 1e-10 for x, y in zip(fit, baseline))
            error = max(abs(x - y) for x, y in zip(fit, actual))
            largest_error = max(largest_error, error)
            assert error < 0.022
            matrix[i, j] = sum(fit)
            freq, fourier[i, j] = spectral_estimate(observed[i], observed[j], 3)
            assert max(abs(x-y) for x, y in zip(freq, actual)) < 0.022
            assert abs(fourier[i, j] - sum(actual)) < 0.022
    for distances in (matrix, fourier):
        assert distances[0, 1] + distances[2, 3] < min(
            distances[0, 2] + distances[1, 3], distances[0, 3] + distances[1, 2])
    print(f"Synthetic quartet passed. Largest square-system error {largest_error:.6f}")


def boundary_design():
    """Test discrete frequencies at the shortest permitted circumference."""
    for length in range(1, 11):
        for n in (2 * length, 2 * length + 1):
            ks = frequencies(n, length)
            assert ks == sorted(set(ks)) and ks[0] == 0 and ks[-1] <= n // 2
            matrix = design(n, length)
            for col in range(length):
                fit = solve(matrix, [row[col] for row in matrix])
                assert max(abs(value - (i == col)) for i, value in enumerate(fit)) < 1e-10


def intensity(n, k, eta):
    return sum(rate * (length + sum(
        cos(2*pi*k*(length-1-2*j)/n) for j in range(length)))
        for length, rate in enumerate(eta, start=1))


def check_projection():
    rng = random.Random(421)
    for length in range(1, 14):
        for n in (2*length, 2*length+1, 3*length+5):
            for _ in range(3):
                eta = [rng.random()/length for _ in range(length)]
                data = [intensity(n, k, eta) for k in range(n)]
                clean, total = project(data, length)
                assert abs(total-sum(eta)) < 1e-12
                assert max(abs(x-y) for x, y in zip(eta, clean)) < 1e-12
                noise = [rng.uniform(-0.2, 0.2) for k in range(n)]
                fit, estimate_total = project([x+y for x, y in zip(data, noise)], length)
                bound = 2*sum(map(abs, noise))/n + abs(noise[0])/2
                assert max(abs(x-y) for x, y in zip(eta, fit)) <= bound + 1e-12
                assert abs(estimate_total-sum(eta)) <= bound + 1e-12
    assert project([0, 0], 1) == ((0.0,), 0.0)
    print('Full-spectrum inversion and perturbation checks passed.')


def event_weights(n, eta):
    return [(s, j, w/(n*sum(eta))) for j, w in enumerate(eta, start=1) if w
            for s in range(n)]


def advance(initial, eta, limit=12):
    """Poisson mixture using an explicit finite transition table."""
    if not sum(eta):
        return initial
    n = len(next(iter(initial)))
    mu = n * sum(eta)
    transitions = event_weights(n, eta)
    layer = initial
    mass = exp(-mu)
    answer = defaultdict(float)
    for m in range(limit+1):
        for w, p in layer.items():
            answer[w] += p * mass
        if m == limit:
            break
        mass *= mu / (m+1)
        nxt = defaultdict(float)
        for w, p in layer.items():
            for s, length, prob in transitions:
                nxt[invert(w, s, length)] += p * prob
        layer = nxt
    assert abs(sum(answer.values())-1) < 2e-13
    return answer


def two_arms():
    root = (1, -3, 4, 2)
    n = len(root)
    left = ((0.014, 0.035), (0, 0.011))
    right = ((0, 0), (0.063, 0))
    eta = [sum(term) for term in zip(*left, *right)]
    laws = []
    for arm in (left, right):
        law = {root: 1.0}
        for exposure in arm:
            law = advance(law, exposure)
        laws.append(law)
    actual = [0j]*n
    second = [0.0]*n
    for x, px in laws[0].items():
        for y, py in laws[1].items():
            for k, z in enumerate(concordances(x, y, range(n), align=False)):
                actual[k] += px*py*z
                second[k] += px*py*abs(z)**2
    variance_bound = 8*sum(j*j*w for j, w in enumerate(eta, start=1))/n
    for k in range(n):
        assert abs(actual[k] - exp(-intensity(n, k, eta))) < 1e-11
        assert -1e-11 <= second[k] - abs(actual[k])**2 <= variance_bound + 1e-11
    result, total = project([-log(abs(x)) for x in actual], len(eta))
    assert max(abs(x-y) for x, y in zip(result, eta)) < 1e-11
    assert abs(total-sum(eta)) < 1e-11
    print('Two-arm Poisson moments and variance bound passed.')


def check_costs():
    word = (1, 2, -3, 4, 5, 6)
    eta = (0.75, 0.25, 0)
    costs = model_costs(len(word), eta)
    assert costs[0] < costs[1] and isinf(costs[2])
    events = event_weights(len(word), eta)
    assert isclose(sum(p for _, _, p in events), 1.)
    for s, length, p in events:
        assert isclose(exp(-costs[length-1]), p)
        assert invert(invert(word, s, length), s, length) == word
    print('Edit probabilities and involutions passed.')


def check_normalization():
    eta = (0.982, 0.012, 0., 0.001, 0.004, 0.001)
    tau = sum(eta)
    height = sum(j*x for j, x in enumerate(eta, start=1))
    epsilon = 0.003
    for cutoff in (2, 4, 6, 9, 16):
        d = cutoff * epsilon + height/(cutoff+1)
        assert d < tau
        bound = 2*d/tau
        for signs in product((-1, 1), repeat=len(eta)):
            y = tuple(x + s*epsilon for x, s in zip(eta, signs))
            result = length_distribution(y, cutoff)
            assert min(result) >= 0 and isclose(sum(result), 1.)
            assert all(x == 0. for x in result[cutoff:])
            assert sum(abs(u - v/tau) for u, v in zip(result, eta)) <= bound + 1e-12
            original = model_costs(24, eta)
            inferred = model_costs(24, result)
            for j, x in enumerate(eta):
                if x/tau > bound:
                    assert abs(inferred[j]-original[j]) <= bound/(x/tau-bound) + 1e-12
    assert length_distribution((-1., 0., 1.), 2) == (0.5, 0.5, 0.)
    print('Length distributions and inferred cost bounds passed.')


def canonical(word):
    if 1 not in word:
        word = reverse_complement(word)
    anchor = word.index(1)
    return word[anchor:] + word[:anchor]


def relative(first, second):
    label = {abs(x): (i if x > 0 else -i) for i, x in enumerate(first, 1)}
    return canonical(tuple(label[x] if x > 0 else -label[-x] for x in second))


def sparse_cases():
    """Bounded exhaustive check for synthetic circles with L equal to two."""
    n = 16
    root = tuple(range(1, n + 1))
    pi = (0.59, 0.41)
    c = -log(min(pi))
    assert 3 * (log(n) + c) < 4 * log(n)
    events = event_weights(n, pi)
    minima = {}
    samples = []
    for m in range(4):
        for sequence in product(events, repeat=m):
            word, cost = root, 0.
            for s, length, weight in sequence:
                word = invert(word, s, length)
                cost -= log(weight)
            key = canonical(word)
            minima[key] = min(cost, minima.get(key, float("inf")))
            samples.append((key, sequence))
    for key, sequence in samples:
        active = [s for s, _, _ in sequence]
        count = sum(any(i != j and min((s-t) % n, (t-s) % n) < 2
                        for j, t in enumerate(active)) for i, s in enumerate(active))
        m = len(active)
        assert (m-count)*log(n) <= minima[key] + 1e-12
        assert minima[key] <= m * (log(n) + c) + 1e-12
    for m in range(5):
        total = 0
        for active in product(range(n), repeat=m):
            total += sum(any(i != j and (s-t) % n in (0, 1, n-1)
                             for j, t in enumerate(active)) for i, s in enumerate(active))
        assert total * n <= (n**m) * m * (m-1) * 4

    internal = invert(root, 0, 2)
    tips = [invert(root, 3, 1), invert(root, 6, 2),
            invert(internal, 9, 1), invert(internal, 12, 2)]
    d = {}
    for i, a in enumerate(tips):
        for j, b in enumerate(tips[:i]):
            key = relative(a, b)
            d[j, i] = minima[key]
            assert isclose(minima[relative(b, a)], d[j, i])
            assert isclose(minima[relative(reverse_complement(a), b[5:]+b[:5])], d[j, i])
    assert d[0, 1] + d[2, 3] < min(d[0, 2]+d[1, 3], d[0, 3]+d[1, 2])
    print('Minimum orbit costs, collision means and sparse quartet passed.')


if __name__ == "__main__":
    check_costs()
    check_normalization()
    boundary_design()
    expected_checks()
    check_projection()
    orientation_ties()
    two_arms()
    simulated_quartet()
    sparse_cases()
