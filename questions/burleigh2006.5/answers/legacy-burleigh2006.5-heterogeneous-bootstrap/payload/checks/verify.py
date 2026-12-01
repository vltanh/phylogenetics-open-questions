#!/usr/bin/env python3
"""Independent exact checks of the finite laws, bounds, and score convolution."""

from fractions import Fraction as F
from itertools import product
from pathlib import Path
import importlib.util
import json
import random

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("profile_support", ROOT / "tools/profile_support.py")
tool = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tool)


def prod(xs):
    out = F(1)
    for x in xs:
        out *= x
    return out


def random_law(rng, size):
    weights = [rng.randint(1, 7) for _ in range(size)]
    return [F(w, sum(weights)) for w in weights]


def full_product(profiles):
    return {x: prod(p[t] for p, t in zip(profiles, x))
            for x in product(*(range(len(p)) for p in profiles))}


def independent_support(candidates, genes, alternative):
    answer = {c: F(0) for c in candidates}
    for trees in product(*(tuple(g["p"]) for g in genes)):
        mass = prod(g["q" if alternative else "p"][t] for g, t in zip(genes, trees))
        costs = [sum((g["costs"][t][j] for g, t in zip(genes, trees)), F(0))
                 for j in range(len(candidates))]
        minimum = min(costs)
        winners = [j for j, value in enumerate(costs) if value == minimum]
        for j in winners:
            answer[candidates[j]] += mass / len(winners)
    return answer


def main():
    rng = random.Random(20261129)
    stats = {"kernel_composition_cases": 0, "kernel_output_cells": 0,
             "score_profile_cases": 0, "support_comparisons": 0,
             "product_tv_comparisons": 0, "sharpness_cases": 0,
             "invalid_input_rejections": 0}

    # Compute the direct alignment -> per-locus tree -> assembled output law.
    # The reference is full nested enumeration; the other expression marginalizes
    # each locus first. Different loci have different finite alphabets.
    for _ in range(64):
        n = rng.randrange(4)
        p = [random_law(rng, rng.randint(1, 3)) for _ in range(n)]
        widths = [rng.randint(1, 3) for _ in range(n)]
        kernels = [[random_law(rng, width) for _ in law]
                   for law, width in zip(p, widths)]
        outputs = rng.randint(1, 4)
        rows = {t: random_law(rng, outputs) for t in product(*(range(w) for w in widths))}
        profiles = [[sum(p[i][a] * kernels[i][a][t] for a in range(len(p[i])))
                     for t in range(widths[i])] for i in range(n)]
        direct = [F(0)] * outputs
        for x in product(*(range(len(law)) for law in p)):
            base = prod(law[a] for law, a in zip(p, x))
            for t, row in rows.items():
                conditional = prod(kernels[i][x[i]][t[i]] for i in range(n))
                for y, value in enumerate(row):
                    direct[y] += base * conditional * value
        assembled = [sum(mass * rows[t][y] for t, mass in full_product(profiles).items())
                     for y in range(outputs)]
        assert direct == assembled and sum(direct) == 1
        stats["kernel_composition_cases"] += 1
        stats["kernel_output_cells"] += outputs

    # An independently enumerated complete product is compared to the program's
    # normalized-score convolution, including negative rational costs and ties.
    for case in range(192):
        n, k = rng.randrange(6), rng.randint(1, 5)
        candidates = [f"candidate_{j}" for j in range(k)]
        genes = []
        for i in range(n):
            width = rng.randint(1, 4)
            p, q = random_law(rng, width), random_law(rng, width)
            labels = [f"gene_{i}_state_{j}" for j in range(width)]
            genes.append({"p": dict(zip(labels, p)), "q": dict(zip(labels, q)),
                          "costs": {t: tuple(F(rng.randint(-2, 3), rng.randint(1, 3))
                                              for _ in range(k)) for t in labels}})
        for alternative in (False, True):
            actual, _ = tool.exact_support(candidates, genes, alternative)
            expected = independent_support(candidates, genes, alternative)
            assert actual == expected
            stats["support_comparisons"] += k
        baseline, _ = tool.exact_support(candidates, genes)
        other, _ = tool.exact_support(candidates, genes, True)
        errors = [tool.total_variation(g["p"], g["q"]) for g in genes]
        bound = 1 - prod(1 - error for error in errors)
        assert all(abs(baseline[c] - other[c]) <= bound for c in candidates)
        P = full_product([list(g["p"].values()) for g in genes])
        Q = full_product([list(g["q"].values()) for g in genes])
        actual_tv = sum(abs(P[x] - Q[x]) for x in P) / 2
        assert actual_tv == 1 - sum(min(P[x], Q[x]) for x in P)
        assert actual_tv <= bound
        stats["product_tv_comparisons"] += 1
        stats["score_profile_cases"] += 1

    # The all-zero atom against independent Bernoulli perturbations attains the
    # upper bound for every grid vector, including 0/1 and the empty product.
    for n in range(5):
        for d in product((F(0), F(1, 4), F(1, 2), F(1)), repeat=n):
            P = full_product([[F(1), F(0)] for _ in d])
            Q = full_product([[1 - value, value] for value in d])
            p_event = sum(mass for state, mass in P.items() if any(state))
            q_event = sum(mass for state, mass in Q.items() if any(state))
            assert p_event == 0 and q_event == 1 - prod(1 - value for value in d)
            assert sum(abs(P[x] - Q[x]) for x in P) / 2 == q_event
            stats["sharpness_cases"] += 1

    demo = json.loads((ROOT / "examples/mixed_models.json").read_text())
    result = tool.analyze(demo)
    assert result["asserted_profile_radius"] == "89/320"
    invalid = [
        {"candidates": ["A"], "genes": [{"states": {"x": {"probability": 0.1, "costs": [0]}}}]},
        {"candidates": ["A"], "genes": [{"states": {"x": {"probability": "1/2", "costs": [0]}}}]},
        {"candidates": ["A", "A"], "genes": []},
        {"candidates": ["A"], "genes": [{"states": {"x": {"probability": 1, "costs": [0, 1]}}}]},
    ]
    for bad in invalid:
        try:
            tool.analyze(bad)
        except ValueError:
            stats["invalid_input_rejections"] += 1
        else:
            raise AssertionError("Invalid input accepted")
    print(json.dumps(stats, indent=2))


if __name__ == "__main__":
    main()
