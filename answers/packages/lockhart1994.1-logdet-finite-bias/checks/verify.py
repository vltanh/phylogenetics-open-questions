"""Exact rational checks for finite LogDet polynomial estimators."""

import argparse
from fractions import Fraction as Q
import json
from math import comb
from pathlib import Path


def count_patterns(n):
    for transitions in range(n + 1):
        for transversions in range(n - transitions + 1):
            yield transitions, transversions


def probability(n, t, v, p, q):
    return comb(n, t) * comb(n - t, v) * p**t * q**v * (1 - p - q)**(n - t - v)


def coefficients(n, t, v, degree, for_transversions):
    """Subset-product estimator for powers of the observed mean."""
    if for_transversions:
        return [Q(2**j * comb(v, j), comb(n, j)) for j in range(1, degree + 1)]
    return [
        Q(sum(2**k * comb(t, k) * comb(v, j - k) for k in range(j + 1)), comb(n, j))
        for j in range(1, degree + 1)
    ]


def inverse_one(retention):
    return 1 / retention - 1


def gamma_one_changes(u, v):
    """Transition/transversion probabilities for population path exponents u, v."""
    q = (1 - 1 / (1 + u)) / 2
    p = (1 - 1 / (1 + v) - q) / 2
    return p, q


def gamma_checks():
    comparisons = 0
    examples = []
    exponents = [Q(1, 4), Q(1, 2), Q(1), Q(2), Q(3)]
    for n in (6, 10, 20):
        patterns = list(count_patterns(n))
        powers = {
            (t, v): (coefficients(n, t, v, n, True), coefficients(n, t, v, n, False))
            for t, v in patterns
        }
        for u in exponents:
            for v in exponents:
                if v < u / 2:
                    continue
                p, q = gamma_one_changes(u, v)
                totals = [Q(0)] * n
                moments = [Q(0)] * n
                means = [Q(0)] * n
                clipped_risk = Q(0)
                target = u + 2 * v
                for t, s in patterns:
                    chance = probability(n, t, s, p, q)
                    clipped = inverse_one(max(Q(1, 4), 1 - Q(2 * s, n)))
                    clipped += 2 * inverse_one(max(Q(1, 4), 1 - Q(2 * t + s, n)))
                    clipped_risk += chance * (clipped - target)**2
                    running = Q(0)
                    a, b = powers[t, s]
                    for j, (z, w) in enumerate(zip(a, b)):
                        totals[j] += chance * (z + 2 * w)
                        running += z + 2 * w
                        means[j] += chance * running
                        moments[j] += chance * (running - target)**2
                for j, total in enumerate(totals, start=1):
                    x, y = 2 * q, 2 * p + q
                    assert total == x**j + 2 * y**j
                    assert target - means[j - 1] == x**(j + 1) / (1 - x) + 2 * y**(j + 1) / (1 - y)
                    comparisons += 2
                examples.append({
                    "sites": n,
                    "u": str(u),
                    "v": str(v),
                    "target": str(target),
                    "clipped_plugin_mse": str(clipped_risk),
                    "degrees_with_lower_mse": [j for j, mse in enumerate(moments, start=1) if mse < clipped_risk],
                    "min_mse_degree": min(range(1, n + 1), key=lambda j: moments[j - 1]),
                    "mse": [str(mse) for mse in moments],
                })
    return comparisons, examples


def multiply(a, b):
    product = [Q(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            product[i + j] += ai * bj
    return product


def chebyshev_polynomial(n):
    """Nonconstant-in-the-series part of the JC approximation for retention >= 1/4."""
    rho = Q(1, 3)
    # z = (2(1 - 4p/3) - 1 - 1/4)/(1 - 1/4) = 1 - 32p/9.
    z = [Q(1), -Q(32, 9)]
    previous, current = [Q(1)], z
    coefficients = [Q(0)] * (n + 1)
    for k in range(1, n + 1):
        for j, value in enumerate(current):
            coefficients[j] += 6 * (-rho)**k * value / k
        following = [2 * value for value in multiply(z, current)]
        for j, value in enumerate(previous):
            following[j] -= value
        previous, current = current, following
    return coefficients


def jc_checks():
    comparisons = 0
    for n in (1, 2, 4, 8, 16, 32):
        coefficients = chebyshev_polynomial(n)
        scores = [
            sum(value * Q(comb(k, j), comb(n, j)) for j, value in enumerate(coefficients))
            for k in range(n + 1)
        ]
        for p in (Q(0), Q(1, 30), Q(1, 10), Q(1, 4), Q(1, 2), Q(9, 16)):
            prediction = sum(value * p**j for j, value in enumerate(coefficients))
            expected = sum(comb(n, k) * p**k * (1 - p)**(n - k) * score for k, score in enumerate(scores))
            assert prediction == expected
            comparisons += 1
    return comparisons


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true", help="Write the exact results record")
    args = parser.parse_args()
    comparisons, examples = gamma_checks()
    improving = sum(bool(example["degrees_with_lower_mse"]) for example in examples)
    full_improving = sum(example["sites"] in example["degrees_with_lower_mse"] for example in examples)
    headline = {
        "gamma_moment_and_bias_checks": comparisons,
        "jc_polynomial_mean_checks": jc_checks(),
        "gamma_mse_cases": len(examples),
        "cases_where_some_degree_beats_clipped_plugin": improving,
        "cases_where_full_degree_beats_clipped_plugin": full_improving,
    }
    results = {**headline, "examples": examples}
    path = Path(__file__).with_name("results.json")
    if args.record:
        path.write_text(json.dumps(results, indent=2) + "\n")
    elif json.loads(path.read_text()) != results:
        raise SystemExit("Recorded rational results differ")
    print(json.dumps(headline, indent=2))


if __name__ == "__main__":
    main()
