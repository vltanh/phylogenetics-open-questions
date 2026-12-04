"""Independent exact comparisons for the support and likelihood certificates."""

from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random
import json

from fit import balanced_pairs, fit_two, mix, oracle, product_likelihood, profile_segment, run
from phylo import cover_error, generator, matrix_grid, parse_tree, pattern_bounds, transition


def alternating_exp(x, terms=33):
    assert 0 <= x <= 1 and terms % 2 == 1
    total = term = F(1)
    for k in range(1, terms + 1):
        term *= -x / k
        total += term
    return total, total - term * x / (terms + 1)


def analytic_binary(rate, frequencies, length, i, j):
    x = length * rate / (2 * frequencies[0] * frequencies[1])
    lo, hi = alternating_exp(x)
    interval = sorted(frequencies[j] + (int(i == j) - frequencies[j]) * z for z in [lo, hi])
    return tuple(interval)


def check_transitions():
    for p, r, t in product([F(1, 3), F(1, 2), F(2, 3)],
                           [F(0), F(1, 2), F(1), F(3, 2)],
                           [F(0), F(1, 10), F(1, 4)]):
        pi = (p, 1 - p)
        q = generator(r, pi, (F(1),))
        assert pi[0] * q[0][1] == pi[1] * q[1][0]
        assert all(sum(row) == 0 for row in q)
        assert sum(pi[i] * -q[i][i] for i in range(2)) == r
        lower, upper = transition(q, t, 14)
        for i, j in product(range(2), repeat=2):
            low, high = analytic_binary(r, pi, t, i, j)
            assert lower[i][j] <= low <= high <= upper[i][j]
    q = generator(F(1), (F(1, 3),) * 3, (F(1, 3),) * 3)
    lo, hi = transition(q, F(1, 2), 12)
    e_low, e_high = alternating_exp(F(3, 4))
    for i, j in product(range(3), repeat=2):
        exact = sorted(F(1, 3) + (int(i == j) - F(1, 3)) * r for r in [e_low, e_high])
        assert lo[i][j] <= exact[0] <= exact[1] <= hi[i][j]


def check_pruning_and_cover():
    length = F(1, 8)
    raw = [{"length": str(length), "child": 0}, {"length": str(length), "child": 1}]
    tree = parse_tree(raw)
    observations = [(tree, pattern, 1) for pattern in product(range(2), repeat=2)]
    for prob in [F(1, 3), F(2, 5), F(1, 2)]:
        pi = (prob, 1 - prob)
        r = F(3, 2)
        for (_, (i, j), _), (low, high) in zip(observations,
                pattern_bounds((r, pi, (F(1),)), observations, 15), strict=True):
            lo, hi = analytic_binary(r, pi, 2 * length, i, j)
            assert low <= pi[i] * lo <= pi[i] * hi <= high
    pi = (F(2, 5), F(3, 5))
    missing = [(tree, (0, None), 1), (tree, (None, None), 1)]
    for (low, high), probability in zip(pattern_bounds((F(1), pi, (F(1),)), missing, 16),
                                         [pi[0], F(1)], strict=True):
        assert low <= probability <= high
    floor, r0, r1, divisor = F(2, 5), F(1, 2), F(3, 2), 36
    atom = (F(97, 100), (F(53, 100), F(47, 100)), (F(1),))
    half_range = (r1 - r0) / (2 * divisor)
    nearest = next(g for g in matrix_grid(2, floor, r0, r1, divisor)
                   if abs(g[0] - atom[0]) <= half_range
                   and abs(g[1][0] - atom[1][0]) <= (1 - 2 * floor) / (2 * divisor))
    e = cover_error(2 * length, 2, floor, r1, r0, divisor)
    assert e < 1
    for (a, b), (c, d) in zip(pattern_bounds(atom, observations, 14),
                              pattern_bounds(nearest, observations, 14), strict=True):
        assert max(b - c, d - a) < e


def check_oracle():
    rng = Random(19831)
    for _ in range(320):
        rates = [F(1, 2), F(3, 2)] + [F(rng.randrange(1, 8), 4) for _ in range(11)]
        scores = [F(rng.randrange(-20, 40), rng.randrange(1, 7)) for _ in rates]
        brute = [scores[i] for i, r in enumerate(rates) if r == 1]
        brute.extend(w * scores[i] + (1 - w) * scores[j] for i, j, w in balanced_pairs(rates))
        best, indices, weights = oracle(rates, scores)
        assert best == max(brute)
        assert all(w >= 0 for w in weights) and sum(weights) == 1
        assert sum(rates[i] * w for i, w in zip(indices, weights, strict=True)) == 1
        assert sum(scores[i] * w for i, w in zip(indices, weights, strict=True)) == best


def check_profile():
    rng = Random(717)
    for _ in range(70):
        left, right = ([F(rng.randrange(0, 11), 10) for _ in range(3)] for _ in range(2))
        counts = [rng.randrange(1, 6) for _ in left]
        low, high, w = profile_segment(left, right, counts, 20)
        assert low == product_likelihood(mix(left, right, w), counts)
        assert low <= high
        for i in range(81):
            assert product_likelihood(mix(left, right, F(i, 80)), counts) <= high
    lo, hi, (indices, weights) = fit_two([F(1)] * 3, [
        [(F(x), F(x)) for x in column] for column in [(1, 0), (0, 1), (0, 0)]
    ], [1, 1], 24)
    assert lo == hi == F(1, 4)
    assert indices == (0, 1) and weights == (F(1, 2), F(1, 2))


def check_synthetic():
    data = json.loads(Path(__file__).with_name("example.json").read_text())
    output = run(data)
    plus = {"slow": "1/2", "fast": "1/2"}
    assert output["fit"] == output["certified_improving_direction"] == plus
    assert F(output["best_two_likelihood_lower"]) > F("1/41")
    assert F(output["best_two_likelihood_upper"]) - F(output["best_two_likelihood_lower"]) < F(1, 1000000)
    assert F(output["bank_gain_factor_per_site_upper"]) > 1
    assert F(output["continuous_gain_factor_per_site_upper"]) >= F(output["bank_gain_factor_per_site_upper"])
    # With three rate-one point profiles, the convex optimum need not fit two classes.
    rates = [F(1)] * 3
    columns = [[(F(int(i == j)), F(int(i == j))) for j in range(3)] for i in range(3)]
    _, two, _ = fit_two(rates, columns, [1] * 3, 12)
    assert two == 0 < product_likelihood([F(1, 3)] * 3, [1] * 3)


if __name__ == "__main__":
    check_transitions()
    check_pruning_and_cover()
    check_oracle()
    check_profile()
    check_synthetic()
    print("Certified transition/pruning, continuous mesh, 320 moment oracles and 70 weight profiles passed.")
    print("The positive-time example certifies the balanced pair as the best two-matrix bank fit.")
