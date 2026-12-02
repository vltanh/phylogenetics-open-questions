#!/usr/bin/env python3
"""Check inverse laws, finite perturbations, NNLS and a parsimony bias witness."""
from argparse import ArgumentParser
from itertools import product
import json
from pathlib import Path
import sys

import numpy as np
from scipy.integrate import quad
from scipy.linalg import expm
from scipy.stats import gamma, invgauss

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from rate_start import (DiscreteRates, GammaRates, InverseGaussianRates, corrected_distance,
                        initialize, path_design, weighted_fit)


def generator(pi, rng):
    exchange = rng.uniform(0.3, 1.7, (len(pi), len(pi)))
    exchange = (exchange + exchange.T) / 2
    np.fill_diagonal(exchange, 0)
    q = exchange * pi
    np.fill_diagonal(q, -q.sum(axis=1))
    return q / (-np.dot(pi, np.diag(q)))


def discrete_joint(pi, q, length, law):
    combined = sum(w * expm(q * (length * rate)) for w, rate in zip(law.weight, law.rate))
    return pi[:, None] * combined


def continuous_joint(pi, q, length, law):
    scales = np.sqrt(pi)
    symmetric = scales[:, None] * q / scales
    eigenvalues, vectors = np.linalg.eigh(symmetric)
    diagonal = law.transform(np.minimum(eigenvalues, 0) * length)
    return scales[:, None] * ((vectors * diagonal) @ vectors.T) * scales


def fixture_alignment():
    rng = np.random.default_rng(532179)
    pi = np.array([0.18, 0.24, 0.32, 0.26])
    q = generator(pi, rng)
    edges = [["a","u"], ["b","u"], ["c","v"], ["d","v"], ["u","v"]]
    truth = np.array([0.14, 0.20, 0.33, 0.16, 0.08])
    directed = [("u", "a", truth[0]), ("u", "b", truth[1]), ("u", "v", truth[4]),
                ("v", "c", truth[2]), ("v", "d", truth[3])]
    sites, p, shape = 60000, 0.13, 1.25
    rates = rng.gamma(shape, 1 / (shape * (1-p)), sites)
    rates[rng.random(sites) < p] = 0
    latent = {"u": rng.choice(4, size=sites, p=pi)}
    scale = np.sqrt(pi)
    eigen, vectors = np.linalg.eigh(scale[:, None] * q / scale)
    for start, end, edge in directed:
        diag = np.exp(rates[:, None] * edge * np.minimum(eigen, 0))
        probs = ((vectors[latent[start]] * diag) @ vectors.T) * scale / scale[latent[start], None]
        cumulative = np.cumsum(np.maximum(0, probs), axis=1)
        latent[end] = (rng.random(sites)[:, None] > cumulative[:, :-1]).sum(axis=1)
    states = np.array(list("ACGT"))
    return {"edges": edges, "alignment": {a: "".join(states[latent[a]]) for a in "abcd"},
            "stationary": pi.tolist(), "rates": {"type": "gamma", "shape": shape, "invariant": p}}, truth


def check():
    rng = np.random.default_rng(101)
    p, shape = 0.23, 1.4
    laws = [GammaRates(shape, p), InverseGaussianRates(shape, p),
            DiscreteRates([(p,0), (0.15,0.3), (0.35,0.9), (0.27,2.1)]), DiscreteRates([(1,1)])]
    densities = [gamma(a=shape, scale=1/shape), invgauss(1/shape, scale=shape)]
    for law, density in zip(laws, densities):
        for x in (-0.02, -0.6, -2.0, -7.0):
            integral = quad(lambda r: density.pdf(r) * np.exp(x * r / (1-p)), 0, np.inf,
                            epsabs=1e-11)[0]
            truth = p + (1-p) * integral
            pred, derivative = law.inverse_and_slope(truth)
            assert np.isclose(law.transform(x), truth, atol=2e-11, rtol=0)
            assert np.isclose(pred, x, atol=1e-9, rtol=0)
            assert derivative > 0
    perturbed = 0
    for law in laws:
        for _ in range(30):
            pi = rng.dirichlet([5]*4)
            q = generator(pi, rng)
            length = rng.uniform(0.0, 2.0)
            matrix = discrete_joint(pi, q, length, law) if isinstance(law, DiscreteRates) else continuous_joint(pi, q, length, law)
            exact = corrected_distance(matrix, pi, law, 0)
            assert exact["accepted"] and abs(exact["distance"] - length) < 2e-10
            noise = rng.normal(size=(4, 4))
            noise -= noise.mean()
            noise *= min(8e-5, matrix.min() / 2) / np.linalg.norm(noise, "fro")
            result = corrected_distance(matrix + noise, pi, law, np.linalg.norm(noise, "fro"))
            assert result["accepted"] and abs(result["distance"] - length) <= result["radius"] + 1e-12
            perturbed += 1
    uniform = np.full(4, 0.25)
    saturation = np.outer(uniform, uniform)
    assert not corrected_distance(saturation, uniform, laws[0], 1e-4)["accepted"]

    spec, truth = fixture_alignment()
    fitted = initialize(**spec)
    assert fitted["status"] == "ok" and fitted["pairs_used"] == 6 and fitted["newick"].endswith(";")
    assert all(branch["interval"][0] <= t <= branch["interval"][1]
               for branch, t in zip(fitted["branches"], truth))
    taxa = sorted(spec["alignment"])
    pair_ids, design, _ = path_design(spec["edges"], taxa)
    assert pair_ids == [("a","b"), ("a","c"), ("a","d"), ("b","c"), ("b","d"), ("c","d")]
    full = np.arange(6) != 1
    singular = np.arange(6) != 0
    assert weighted_fit(design[singular], (design @ truth)[singular], np.zeros(5), np.ones(5)) is None
    reduced, _ = weighted_fit(design[full], (design @ truth)[full], np.zeros(5), np.ones(5))
    assert np.allclose(reduced, truth)
    nnls_checks = 0
    for _ in range(100):
        truth_sample = rng.uniform(0, 0.3, 5)
        truth_sample[rng.integers(0, 5)] = 0.0
        noise = rng.uniform(-0.07, 0.07, 6)
        fitted, error = weighted_fit(design, design @ truth_sample + noise, np.abs(noise), rng.uniform(0.2, 3, 6))
        assert np.all(fitted >= 0) and np.all(np.abs(fitted-truth_sample) <= error + 1e-12)
        nnls_checks += 1

    true_length = 0.4
    law = laws[2]
    changed = parsimony = 0.0
    # Conditional JC tip probabilities, with one rate shared by all three edges.
    for w, r in zip(law.weight, law.rate):
        e = np.exp(-4 * true_length * r / 3)
        row = np.full(4, (1-e)/4)
        row[0] = (1+3*e)/4
        changed += w * (1-row[0])
        for triple in product(range(4), repeat=3):
            probability = np.prod(row[list(triple)])
            score = 3 - max(triple.count(x) for x in triple)
            parsimony += w * probability * score / 3
    inferred_time = -0.75 * law.inverse_and_slope(1-4*parsimony/3)[0]
    assert 0 < inferred_time < true_length and parsimony < changed
    print(json.dumps({"certified_pair_perturbations": perturbed, "weighted_edge_trials": nnls_checks,
                      "simulated_shared_rate_sites": 60000, "retained_pair_rank_cases": 2,
                      "parsimony_population": {"truth": true_length, "inferred": inferred_time}}, indent=2))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--example", type=Path, help="write a reproducible alignment input JSON")
    args = parser.parse_args()
    if args.example:
        spec, _ = fixture_alignment()
        args.example.write_text(json.dumps(spec) + "\n")
    else:
        check()
