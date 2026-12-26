"""Synthetic exact probability and floating-point fitting / validation checks."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, inf, isclose, log, log1p
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from quartet_pl import (ALPHABET, SPLITS, canonical, certified_split, compare_holdout, fit_grid,
                         fourier_scores, grid_error_bound, objective, quartet_probability,
                         select_penalty, squared_distance)


def naive_probability(split, branch, pattern):
    def emission(edge, anc):
        return 1 - branch[edge] if anc == pattern[edge] else branch[edge] / 3

    a, b, c, d = split
    return sum(emission(a, u) * emission(b, u) * emission(c, v) * emission(d, v)
               * (1 - branch[4] if u == v else branch[4] / 3) / 4
               for u, v in product(range(4), repeat=2))


def check_jc():
    branchsets = [(Q(0),)*5, (Q(3, 4),)*5, tuple(Q(i, 8) for i in range(1, 6)),
                  (Q(1, 10), Q(1, 4), Q(1, 8), Q(5, 8), Q(0))]
    count = 0
    for split in SPLITS:
        for branch in branchsets:
            law = {x: quartet_probability(split, branch, x) for x in ALPHABET}
            assert sum(law.values()) == 1 and min(law.values()) >= 0
            for x, q in law.items():
                assert q == naive_probability(split, branch, x) == law[canonical(x)]
                count += 1
            u = [1 - 4 * v / 3 for v in branch]
            base = u[0] * u[1] * u[2] * u[3]
            assert fourier_scores(law) == tuple(base if i == split else base * u[4] for i in SPLITS)
    true = SPLITS[0]
    actual = {p: (quartet_probability(true, branchsets[2], p) +
                  quartet_probability(true, (Q(1, 20),) * 4 + (Q(1, 4),), p)) / 2
              for p in ALPHABET}
    stats = fourier_scores(actual)
    gap = stats[0] - stats[1]
    assert gap > 0 and stats[1] == stats[2]
    wrong = {p: quartet_probability(SPLITS[1], branchsets[2], p) for p in ALPHABET}
    tv = sum(abs(p - wrong[x]) for x, p in actual.items()) / 2
    assert tv >= gap / 4
    assert certified_split({x: round(p * 300000) for x, p in actual.items()}, .05)[0] == true
    uniform = {p: 1 for p in ALPHABET}
    assert certified_split(uniform, .05) == (None, 0.0)
    return count


def check_profile():
    states = ((0, 0, 1, 1), (0, 0, 0, 0))
    counts = dict(zip(states, (2, 3)))
    weights = (0.4, 0.6)
    topology = SPLITS[0]
    points = tuple(product((0.0, .75), repeat=5))
    eta = 3.0
    best = -inf
    def val(q):
        return log(q) if q > 0 else -inf
    base = [{p: val(quartet_probability(topology, p, x)) for p in points} for x in states]
    for c, p, q in product(points, repeat=3):
        score = (weights[0] * (base[0][p] - eta * squared_distance(p, c))
                 + weights[1] * (base[1][q] - eta * squared_distance(q, c)))
        best = max(best, score)
    fit, = fit_grid(counts, [eta], 1, [topology])
    assert isclose(fit.joint_grid_value, best, abs_tol=1e-13)
    assert fit.joint_grid_value <= fit.objective_value <= fit.optimum_upper

    rng = Random(73)
    for n in (2, 5, 9):
        uniform = [1 / n] * n
        for _ in range(70):
            vectors = tuple(tuple(rng.randrange(1, 15) / 20 for _ in range(5)) for _ in range(n))
            subdivisions = rng.randrange(2, 12)
            h = .75 / subdivisions
            rounded = tuple(tuple(min(1 + int(p / h), subdivisions) * h for p in v) for v in vectors)
            patterns = rng.choices(ALPHABET, k=n)
            logs = tuple(val(quartet_probability(topology, p, x)) for p, x in zip(vectors, patterns))
            rlog = tuple(val(quartet_probability(topology, p, x)) for p, x in zip(rounded, patterns))
            assert all(r >= v - 5 * log1p(4 * h) - 1e-14 for r, v in zip(rlog, logs))
            center = tuple(round(sum(col) / n / h) * h for col in zip(*rounded))
            after = sum(w * (p - eta * squared_distance(center, row))
                        for w, p, row in zip(uniform, rlog, rounded))
            assert after >= objective(logs, uniform, vectors, eta) - grid_error_bound(subdivisions, eta) - 1e-13
    return 32**3, 210


def check_coverage():
    predictors = ({0: .7, 1: .3}, {0: .35, 1: .65})
    losses = tuple(log(predictors[1][i] / predictors[0][i]) for i in range(2))
    alpha = .1
    for size, truth in product((25, 110, 500), (Q(1, 4), Q(2, 5), Q(3, 4))):
        exact_failure = Q(0)
        mu = float(truth) * losses[0] + float(1 - truth) * losses[1]
        for zeros in range(size + 1):
            _, pair = compare_holdout(predictors, {0: zeros, 1: size - zeros}, alpha, .5, 2)
            row, = pair
            if abs(row.difference - mu) > row.radius:
                exact_failure += comb(size, zeros) * truth**zeros * (1-truth)**(size-zeros)
        assert exact_failure <= Q(1, 10)


def check_example():
    truth = [0.52 * quartet_probability(SPLITS[0], (.03,.03,.5,.5,.22), x)
             + 0.48 * quartet_probability(SPLITS[0], (.5,.5,.04,.03,.22), x)
             for x in ALPHABET]
    rng = Random(2008)
    train = Counter(rng.choices(ALPHABET, weights=truth, k=450))
    test = Counter(rng.choices(ALPHABET, weights=truth, k=15000))
    fits = fit_grid(train, (0, .25, 1, 4, inf), 2, [SPLITS[0]])
    for fit in fits:
        q = fit.predictive(.02)
        assert min(q.values()) >= .02 / 256 and isclose(sum(q.values()), 1, abs_tol=1e-13)
    selected, retained, _ = select_penalty(fits, test, .05, .02)
    assert retained == (0, 1, 2) and fits[selected].eta == 1
    return tuple(fits[i].eta for i in retained)


if __name__ == "__main__":
    print(f"{check_jc()} exact JC probabilities and Fourier checks")
    triples, rounding = check_profile()
    print(f"{triples} enumerated grid triples and {rounding} rounding checks")
    check_coverage()
    print("9 exact binomial probability checks for paired interval coverage")
    print(f"Synthetic holdout finalists {check_example()}")
