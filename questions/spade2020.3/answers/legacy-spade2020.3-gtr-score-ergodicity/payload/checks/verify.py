#!/usr/bin/env python3
"""Independent finite checks, not a proof or Lean compilation.

Exact rational checks cover generator/reset identities, zero-factor products,
mixtures, and Gaussian tail geometry. The optional --numerical mode checks the
actual matrix exponential and an actual pruning likelihood using SciPy.
"""
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
import argparse
import json
import random

from certificate import certificate


def mm(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def generators(rng):
    for n in range(2, 7):
        for _ in range(12):
            raw = [rng.randrange(1, 10) for _ in range(n)]
            pi = [F(x, sum(raw)) for x in raw]
            r = [[F(0) for _ in range(n)] for _ in range(n)]
            for i in range(n):
                for j in range(i):
                    r[i][j] = r[j][i] = F(rng.randrange(1, 12), rng.randrange(1, 7))
            q = [[r[i][j] * pi[j] for j in range(n)] for i in range(n)]
            for i in range(n):
                q[i][i] = -sum(q[i])
            yield pi, r, q


def exact_checks():
    rng = random.Random(20261130)
    counts = {"generator_reset_models": 0, "zero_safe_product_cases": 0,
              "weighted_mixture_cases": 0, "gaussian_geometry_cases": 0,
              "rejected_invalid_models": 0}
    models = list(generators(rng))
    for pi, r, q in models:
        n = len(pi)
        lam = min(r[i][j] for i in range(n) for j in range(n) if i != j)
        reset = [pi[:] for _ in range(n)]
        rem = [[q[i][j] - lam * (pi[j] - int(i == j)) for j in range(n)] for i in range(n)]
        zero = [[F(0)] * n for _ in range(n)]
        assert all(sum(row) == 0 for row in rem)
        assert all(rem[i][j] >= 0 for i in range(n) for j in range(n) if i != j)
        assert mm(reset, reset) == reset
        assert mm(q, reset) == mm(reset, q) == zero
        assert mm(rem, reset) == mm(reset, rem) == zero
        assert mm(q, rem) == mm(rem, q)
        info = certificate({"frequencies": list(map(str, pi)),
                            "exchangeabilities": [list(map(str, row)) for row in r]})
        assert F(info["log_time_score_bound"]) > 0
        counts["generator_reset_models"] += 1
    # Exhaustive zero-safe products of up to four factors, with extremal slopes.
    for n in range(5):
        for ps in product([F(0), F(1, 3), F(1)], repeat=n):
            bs = [F(i + 1, 2) for i in range(n)]
            for signs in product([-1, 1], repeat=n):
                ds = [signs[i] * bs[i] * ps[i] for i in range(n)]
                derivative = sum(ds[i] * prod(ps[:i] + ps[i+1:]) for i in range(n))
                assert abs(derivative) <= sum(bs) * prod(ps)
                counts["zero_safe_product_cases"] += 1
    # Distinct weights and cancellation, including zero probabilities and zero weights.
    for _ in range(600):
        size = rng.randrange(0, 10)
        c = [F(rng.randrange(0, 7), 7) for _ in range(size)]
        p = [F(rng.randrange(0, 9), 8) for _ in range(size)]
        B = F(rng.randrange(0, 8), 3)
        d = [B * p[i] * F(rng.randrange(-5, 6), 5) for i in range(size)]
        assert abs(sum(c[i] * d[i] for i in range(size))) <= B * sum(c[i] * p[i] for i in range(size))
        counts["weighted_mixture_cases"] += 1
    # Rational unit directions let us check vector statements exactly, including
    # the contour inequality after a justified sign-preserving squaring step.
    directions = [(F(1), F(0)), (F(0), F(1)), (F(3, 5), F(4, 5)),
                  (F(-5, 13), F(12, 13)), (F(-4, 5), F(-3, 5))]
    for a, b, C, M in product([F(1, 2), F(1), F(3)], [F(3), F(5)],
                               [F(0), F(1, 2), F(7)], [F(0), F(1), F(8)]):
        if b < a:
            continue
        R = max(F(1), 2 * C / a, 2 * M / a)
        for u, z in product(directions, repeat=2):
            for r in [R, R + 1, 10 * R]:
                w = [r * x for x in u]
                v = [a * w[0], b * w[1]]
                h = [C * x for x in z]
                g = [-v[i] + h[i] for i in range(2)]
                d = sum(w[i] * g[i] for i in range(2))
                n2 = sum(x*x for x in g)
                assert d <= -a * r*r + C*r
                assert n2 <= (b*r + C)**2
                assert n2 > 0 and d < 0
                assert d/r <= -M
                # d/(r sqrt(n2)) <= -a/(2b+a), both sides negative.
                assert d*d * (2*b+a)**2 >= a*a * r*r * n2
                counts["gaussian_geometry_cases"] += 1
    data = json.loads(Path(__file__).with_name("example.json").read_text())
    assert certificate(data)["log_time_score_bound"] == "34"
    invalid = [dict(data, frequencies=[0, F(1, 3), F(1, 3), F(1, 3)]),
               dict(data, frequencies=[F(1, 2)] * 4),
               dict(data, exchangeabilities=[[0, 0, 2, 3], [0, 0, 4, 5], [2, 4, 0, 6], [3, 5, 6, 0]])]
    for data in invalid:
        try:
            certificate(data)
        except ValueError:
            counts["rejected_invalid_models"] += 1
        else:
            raise AssertionError("Invalid model was accepted")
    return counts, models


def numerical_checks(models):
    import numpy as np
    from scipy.linalg import expm
    rng = np.random.default_rng(20261130)
    count = 0
    worst_ratio = 0.0
    for pi, r, q in models:
        n = len(pi)
        pi, r, q = np.array(pi, dtype=float), np.array(r, dtype=float), np.array(q, dtype=float)
        lam = min(r[i, j] for i in range(n) for j in range(n) if i != j)
        kappa = max(-np.diag(q))
        B = kappa / (lam * min(pi))
        reset = np.tile(pi, (n, 1))
        rem = q - lam * (reset - np.eye(n))
        for t in np.concatenate(([0], np.logspace(-7, 2, 21))):
            p, s = expm(t*q), expm(t*rem)
            rho = np.exp(-lam*t)
            assert np.max(np.abs(p - ((1-rho)*reset + rho*s))) < 3e-12
            derivative = q @ p
            assert np.max(np.abs(derivative - rho*(q @ s))) < 3e-12
            assert np.all(np.abs(t*derivative) <= B*p + 3e-12)
            assert np.all(p >= (1-rho)*reset - 3e-12)
            if t:
                worst_ratio = max(worst_ratio, float(np.max(np.abs(t*derivative)/(B*p))))
            count += n*n
    # Actual three-tip star, two sites, with a correlated latent two-site rate.
    # Include invariant mass: its contribution vanishes for nonconstant sites.
    pi, _, q = models[24]  # a four-state model
    pi, q = np.array(pi, dtype=float), np.array(q, dtype=float)
    lam = min(q[i,j]/pi[j] for i in range(4) for j in range(4) if i != j)
    B = max(-np.diag(q)) / (lam*min(pi))
    rates = [(0.0, 0.0), (0.05, 8.0), (6.0, 0.2), (1.0, 1.0)]
    weights = [0.15, 0.25, 0.35, 0.25]
    observations = [(0, 1, 2), (1, 1, 3)]

    def likelihood(w):
        total, gradient = 0.0, np.zeros(3)
        for weight, rate_pair in zip(weights, rates):
            site_p, site_d = [], []
            for obs, rate in zip(observations, rate_pair):
                matrices = [expm(rate*np.exp(w[e])*q) for e in range(3)]
                slopes = [rate*np.exp(w[e])*(q@matrices[e]) for e in range(3)]
                value = sum(pi[a]*prod(matrices[e][a,obs[e]] for e in range(3)) for a in range(4))
                deriv = np.array([sum(pi[a]*slopes[e][a,obs[e]]*
                    prod(matrices[f][a,obs[f]] for f in range(3) if f != e) for a in range(4)) for e in range(3)])
                site_p.append(value)
                site_d.append(deriv)
            total += weight*site_p[0]*site_p[1]
            gradient += weight*(site_d[0]*site_p[1]+site_d[1]*site_p[0])
        return total, gradient

    for _ in range(80):
        w = rng.uniform(-5, 3, 3)
        p, d = likelihood(w)
        assert p > 0 and np.all(np.abs(d) <= 2*B*p + 1e-13)
        for e in range(3):
            step = np.zeros(3)
            step[e] = 1e-5
            finite_difference = (likelihood(w+step)[0]-likelihood(w-step)[0])/(2e-5)
            assert abs(finite_difference-d[e]) < 1e-8*max(1, abs(d[e]))
    return {"matrix_entry_checks": count, "max_observed_fraction_of_bound": worst_ratio,
            "dependent_rate_likelihoods": 80, "finite_difference_coordinates": 240}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--numerical", action="store_true")
    args = parser.parse_args()
    result, models = exact_checks()
    if args.numerical:
        result["numerical"] = numerical_checks(models)
    result["status"] = "passed; finite checks are not a proof or Lean kernel verification"
    print(json.dumps(result, indent=2))
