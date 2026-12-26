"""Exact quartet information and a reproducible likelihood mutation example."""

from fractions import Fraction as F
from itertools import combinations, product
from math import exp, log, prod, sqrt
from random import Random


EDGES = ((0, 4), (1, 4), (2, 5), (3, 5), (4, 5))
PAIR_PATHS = ((0, 1), (0, 4, 2), (0, 4, 3), (1, 4, 2), (1, 4, 3), (2, 3))
PATTERNS = tuple(product((-1, 1), repeat=4))


def leaf_probability(fidelities, tip_states):
    likelihood = 0
    for hidden_states in product((-1, 1), repeat=2):
        states = tip_states + hidden_states
        likelihood += prod(
            (1 + fidelity * states[i] * states[j]) / 2
            for (i, j), fidelity in zip(EDGES, fidelities)
        ) / 2
    return likelihood


def determinant(matrix):
    a = [list(row) for row in matrix]
    value = 1
    for i in range(len(a)):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            value = -value
            a[i], a[pivot] = a[pivot], a[i]
        value *= a[i][i]
        for j in range(i + 1, len(a)):
            factor = a[j][i] / a[i][i]
            a[j] = [x - factor * y for x, y in zip(a[j], a[i])]
    return value


def information_certificate():
    center = (F(1, 2),) * 5
    weights = [leaf_probability(center, tip) for tip in PATTERNS]
    assert sum(weights) == 1
    assert all(weight > 0 and (2048 * weight).denominator == 1 for weight in weights)
    derivatives = [
        [leaf_probability(center[:j] + (F(1),) + center[j + 1:], tip)
         - leaf_probability(center[:j] + (F(0),) + center[j + 1:], tip)
         for j in range(5)]
        for tip in PATTERNS
    ]
    information = [
        [sum(row[i] * row[j] / weight for row, weight in zip(derivatives, weights))
         for j in range(5)]
        for i in range(5)
    ]
    minors = [determinant([row[:n] for row in information[:n]]) for n in range(1, 6)]
    assert all(minor > 0 for minor in minors)
    for (i, j), path in zip(combinations(range(4), 2), PAIR_PATHS):
        assert sum(tip[i] * tip[j] * weight for tip, weight in zip(PATTERNS, weights)) == F(1, 2)**len(path)
        assert [
            sum(tip[i] * tip[j] * row[k] for tip, row in zip(PATTERNS, derivatives))
            for k in range(5)
        ] == [F(1, 2)**(len(path) - 1) if k in path else 0 for k in range(5)]
    return weights, minors


# For the symmetric two-state quartet, odd Fourier moments vanish.
EVEN_TERMS = [
    (
        tuple(tip[i] * tip[j] for i, j in combinations(range(4), 2)),
        prod(tip),
    )
    for tip in PATTERNS[:8]
]


def log_likelihood(log_lengths, weights):
    fidelity = [exp(-2 * exp(x)) for x in log_lengths]
    pair_moments = [prod(fidelity[j] for j in path) for path in PAIR_PATHS]
    full_moment = prod(fidelity[:4])
    return sum(
        2 * float(weight) * log(
            (1 + sum(c * m for c, m in zip(coefficients, pair_moments)) + parity * full_moment) / 16
        )
        for weight, (coefficients, parity) in zip(weights, EVEN_TERMS)
    )


def poll(f, initial, radius, curvature, target_gap, optimum):
    parent = initial
    score = f(parent)
    scores = [score]
    failures = 0
    for _ in range(20000):
        trials = [
            parent[:j] + (x + sign * radius,) + parent[j + 1:]
            for j, x in enumerate(parent)
            for sign in (-1, 1)
        ]
        proposed_score, proposed = max((f(point), point) for point in trials)
        gain = max(0, proposed_score - score)
        if gain >= curvature * radius**2 / 2:
            parent, score = proposed, proposed_score
        else:
            failures += 1
            new_radius = max(radius / 4, sqrt(gain / (2 * curvature)))
            assert radius / 4 <= new_radius <= radius / 2
            radius = new_radius
        scores.append(score)
        if optimum - score <= target_gap:
            return scores, failures
    raise AssertionError("poll did not reach the reference target")


def fixed_spectrum(f, initial, evaluations, seed, block_size, shape):
    rng = Random(seed)
    parent = initial
    score = f(parent)
    for _ in range(evaluations):
        proposed = list(parent)
        for j in rng.sample(range(len(parent)), block_size):
            proposed[j] += log(rng.gammavariate(shape, 1 / shape))
        proposed_score = f(proposed)
        if proposed_score > score:
            parent, score = tuple(proposed), proposed_score
    return score


def main():
    weights, minors = information_certificate()
    print("Exact leading fidelity-information minors:", minors)
    for fids in ((0.5,) * 5, (0.42, 0.55, 0.61, 0.37, 0.53)):
        coords = tuple(log(-log(value) / 2) for value in fids)
        slow = sum(float(w) * log(leaf_probability(fids, tip)) for w, tip in zip(weights, PATTERNS))
        assert abs(log_likelihood(coords, weights) - slow) < 1e-12

    center = (log(log(2) / 2),) * 5
    initial = tuple(x + delta for x, delta in zip(center, [.05, -.034, -.04, .025, .06]))

    def objective(x):
        return log_likelihood(x, weights)

    optimum = objective(center)
    target = 1e-9
    def objective_in_box(x):
        assert all(abs(value - anchor) < .25 for value, anchor in zip(x, center))
        return objective(x)

    scores, failures = poll(objective_in_box, initial, .045, 1, target, optimum)
    evaluations = 10 * (len(scores) - 1)
    assert all(right >= left for left, right in zip(scores, scores[1:]))
    assert 0 <= optimum - scores[-1] <= target
    print(f"Adaptive paired mutations: {evaluations} evaluations, {failures} failed polls,"
          f" final gap {optimum - scores[-1]:.4g}")

    for block_size in (1, 5):
        gaps = [
            optimum - fixed_spectrum(objective, initial, evaluations, seed, block_size, 200)
            for seed in range(5)
        ]
        assert all(0 <= gap <= optimum - scores[0] for gap in gaps)
        print(f"Fixed Gamma block {block_size}, same budget: gaps",
              ", ".join(f"{gap:.4g}" for gap in gaps))


if __name__ == "__main__":
    main()
