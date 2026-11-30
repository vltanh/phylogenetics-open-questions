#!/usr/bin/env python3
"""Independent full-word generator checks, including substitutions and rebirths."""
from fractions import Fraction as F
import itertools
import math
import random

import numpy as np
from scipy.linalg import expm
import sympy as sp

from likelihood import compute


def full_generator(words, mass, pi, Q, death, hazards):
    index = {w: i for i, w in enumerate(words)}
    eta = np.array([mass[len(w)] * math.prod(pi[a] for a in w) for w in words])
    G = np.zeros((len(words), len(words)))
    for i, x in enumerate(words):
        rate = hazards[len(x)]
        G[i] += rate * eta
        G[i, i] -= rate
        for pos, a in enumerate(x):
            # Events deleting different copies of the same letter remain distinct.
            y = x[:pos] + x[pos + 1:]
            G[i, index[y]] += death
            G[i, i] -= death
            for b in range(len(pi)):
                if a != b:
                    y = x[:pos] + (b,) + x[pos + 1:]
                    G[i, index[y]] += Q[a, b]
                    G[i, i] -= Q[a, b]
    return eta, G


def main():
    p, A, D, death, L, n = sp.symbols("p A D death L n", positive=True)
    Dexpr = (1 - p) * (A - 1) / p
    assert sp.factor((1 - p) + p * Dexpr - A * (1 - p)) == 0
    assert sp.factor(death * A - death - death * p / (1 - p) * Dexpr) == 0
    assert sp.factor(death * n + death * (L - n) / (1 - p)
                     - (death * L / (1 - p) - death * p / (1 - p) * n)) == 0
    # Independent exact forward balance for many unrelated finite target laws.
    rng = random.Random(276)
    exact_laws = 0
    for cap in range(8):
        for _ in range(10):
            raw = [rng.randint(1, 30) for _ in range(cap + 1)]
            mass = [F(x, sum(raw)) for x in raw] + [F(0)]
            mu, kappa = F(3, 7), F(3 * cap, 7)
            q = [kappa - mu * j + mu * (j + 1) * mass[j + 1] / mass[j]
                 for j in range(cap + 1)]
            assert all(x >= 0 for x in q)
            assert sum(mass[j] * q[j] for j in range(cap + 1)) == kappa
            assert q[-1] == 0
            for j in range(cap + 1):
                assert mu * (j + 1) * mass[j + 1] - mu * j * mass[j] + kappa * mass[j] - mass[j] * q[j] == 0
            if cap:
                assert kappa - F(1, 100) - mu * cap < 0
            exact_laws += 1

    experiments = []
    for cap in range(5):
        for occupancy in [.2, .6, .8]:
            for t in [0., .1, 1.3]:
                experiments.append((cap, occupancy, t, [.3, .7],
                                    np.array([[-.84, .84], [.36, -.36]]), .7, None))
    # A nonreversible substitution process, zero deletion, and a one-letter alphabet.
    experiments += [
        (3, .4, .8, [1 / 3] * 3, np.array([[-1., 1., 0.], [0., -1., 1.], [1., 0., -1.]]), .9, None),
        (3, .4, .8, [.3, .7], np.array([[-.84, .84], [.36, -.36]]), 0., None),
        (5, .7, 1.2, [1.], np.zeros((1, 1)), .8, None),
    ]
    for cap in range(1, 5):
        raw = [rng.randint(1, 12) for _ in range(cap + 1)]
        mass = np.array(raw, dtype=float) / sum(raw)
        experiments.append((cap, .5, .7, [.3, .7], np.array([[-.84, .84], [.36, -.36]]), .6, mass))

    pair_checks = 0
    asymmetries = 0
    for cap, occupancy, t, pi, Q, mu, arbitrary in experiments:
        alphabet = list("ABC"[:len(pi)])
        words = [w for k in range(cap + 1) for w in itertools.product(range(len(pi)), repeat=k)]
        if arbitrary is None:
            mass = np.array([math.comb(cap, k) * occupancy ** k * (1 - occupancy) ** (cap - k)
                             for k in range(cap + 1)])
            hazards = [mu * (cap - k) / (1 - occupancy) for k in range(cap + 1)]
        else:
            mass = arbitrary
            hazards = [mu * (cap - k) + (mu * (k + 1) * mass[k + 1] / mass[k] if k < cap else 0)
                       for k in range(cap + 1)]
        eta, G = full_generator(words, mass, pi, Q, mu, hazards)
        assert np.max(np.abs(G.sum(axis=1))) < 3e-13
        assert np.max(np.abs(eta @ G)) < 3e-13
        exact = expm(t * G)
        assert np.max(np.abs(eta @ exact - eta)) < 3e-13
        pairs = [(i, j) for i in range(len(words)) for j in range(len(words))]
        if len(pairs) > 300:
            pairs = rng.sample(pairs, 300)
        for i, j in pairs:
            data = {"alphabet": alphabet, "pi": pi, "Q": Q.tolist(), "capacity": cap,
                    "occupancy": occupancy, "deletion_rate": mu, "time": t,
                    "ancestor": [alphabet[a] for a in words[i]],
                    "descendant": [alphabet[a] for a in words[j]]}
            if arbitrary is not None:
                data["length_probabilities"] = list(mass)
            got = compute(data)
            assert abs(got["likelihood"] - exact[i, j]) < 3e-12, (data, got, exact[i, j])
            pair_checks += 1
        if cap >= 2 and mu > 0:
            i, j = 0, len(words) - 1
            assert eta[i] * G[i, j] > eta[j] * G[j, i]
            asymmetries += 1

    invalid = [
        {"length_probabilities": [.5, 0, .5]},
        {"length_probabilities": [.2, .3, .5], "mean_rebirth_rate": .1},
        {"capacity": 2, "occupancy": 0},
        {"capacity": 2, "occupancy": 1},
    ]
    base = {"alphabet": "A", "pi": [1], "deletion_rate": 1,
            "time": 1, "ancestor": "A", "descendant": "A"}
    for override in invalid:
        try:
            compute(base | override)
        except ValueError:
            pass
        else:
            raise AssertionError("An invalid parameter set was accepted")
    print(f"PASS: 3 symbolic identities; {exact_laws} exact finite-target laws; "
          f"{len(experiments)} full-word generator exponentials; {pair_checks} likelihood comparisons; "
          f"{asymmetries} irreversible flows; {len(invalid)} invalid-input rejections.")


if __name__ == "__main__":
    main()
