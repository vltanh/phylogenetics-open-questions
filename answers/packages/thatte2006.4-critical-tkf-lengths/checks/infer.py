#!/usr/bin/env python3
"""Exact population-moment reconstruction for critical birth/death/immigration.

Input numbers must be integers or rational/decimal strings (JSON floats rejected).
Output endpoints are exact rational enclosures, not rounded decimal certificates.
The model assumptions, including existence of an integer-valued root law, are
external. This program reconstructs and checks the algebraic moment hierarchy;
it is not a formal refinement of the Lean proofs or a noisy-data tree estimator.
"""

import argparse
from fractions import Fraction as F
from math import isqrt
import json
from pathlib import Path


def rational(value):
    if isinstance(value, bool) or isinstance(value, float):
        raise ValueError("use integer or rational/decimal string input, not JSON floats")
    return F(value)


def sqrt_interval(x, bits=80):
    """Enclose sqrt(x) using integer arithmetic, width at most 2**(-bits)."""
    if x < 0 or bits < 1:
        raise ValueError("nonnegative radicand and positive precision required")
    scale = 1 << bits
    k = isqrt((x.numerator * scale * scale) // x.denominator)
    lo = F(k, scale)
    return (lo, lo if lo * lo == x else F(k + 1, scale))


def ancestor_interval(alpha, invariant, covariance, bits):
    q = covariance - invariant
    if q < 0:
        raise ValueError("negative quadratic ancestor quantity")
    lo, hi = sqrt_interval(alpha * alpha + 4 * alpha * q, bits)
    return max(F(0), (lo - alpha) / 2), (hi - alpha) / 2


def interval_json(bounds):
    return {"lower": str(bounds[0]), "upper": str(bounds[1])}


def reconstruct(data, bits=80):
    labels = data["labels"]
    n = len(labels)
    if n < 2 or len(set(labels)) != n or not all(isinstance(x, str) for x in labels):
        raise ValueError("at least two distinct string leaf labels required")
    m = list(map(rational, data["means"]))
    v = list(map(rational, data["variances"]))
    c = [list(map(rational, row)) for row in data["covariance"]]
    if len(m) != n or len(v) != n or len(c) != n or any(len(row) != n for row in c):
        raise ValueError("inconsistent dimensions")
    if min(m) < 0 or min(v) < 0:
        raise ValueError("means and variances must be nonnegative")
    for i in range(n):
        if c[i][i] != v[i]:
            raise ValueError("covariance diagonal must equal variances")
        for j in range(n):
            if c[i][j] != c[j][i] or not 0 <= c[i][j] <= min(v[i], v[j]):
                raise ValueError("invalid symmetric covariance hierarchy")
            for k in range(n):
                if c[i][j] < min(c[i][k], c[j][k]):
                    raise ValueError("covariances violate the rooted hierarchy inequality")
    requested = data.get("alpha", "auto")
    if requested == "auto":
        pair = next(((i, j) for i in range(n) for j in range(i) if m[i] != m[j]), None)
        if pair is None:
            raise ValueError("alpha calibration needs two unequal leaf means; supply known alpha")
        i, j = pair
        denominator = v[i] - v[j] - (m[i] - m[j])
        if denominator == 0:
            raise ValueError("zero alpha calibration denominator")
        alpha = (m[i] ** 2 - m[j] ** 2) / denominator
        if alpha <= 0:
            raise ValueError("calibrated alpha must be strictly positive")
    else:
        alpha = rational(requested)
        if alpha < 0:
            raise ValueError("alpha must be nonnegative")
    if alpha == 0:
        if any(x != m[0] for x in m) or m[0] <= 0:
            raise ValueError("alpha=0 needs a common strictly positive mean")
        invariant = None
    else:
        invariants = [v[i] - m[i] ** 2 / alpha - m[i] for i in range(n)]
        if any(x != invariants[0] for x in invariants):
            raise ValueError("leaf moment invariants disagree")
        invariant = invariants[0]

    whole = frozenset(range(n))
    clusters = {whole, *(frozenset([i]) for i in range(n))}
    for i in range(n):
        for j in range(i):
            clusters.add(frozenset(k for k in range(n) if c[i][k] >= c[i][j]))
    ordered = sorted(clusters, key=lambda s: (len(s), tuple(sorted(s))))
    for a in ordered:
        for b in ordered:
            if a & b and not (a <= b or b <= a):
                raise ValueError("non-laminar cluster family")
    covariance_of = {
        s: v[next(iter(s))] if len(s) == 1 else min(c[i][j] for i in s for j in s if i != j)
        for s in ordered
    }
    root_variance = covariance_of[whole]
    if alpha:
        means_of = {s: ancestor_interval(alpha, invariant, covariance_of[s], bits) for s in ordered}
        for i in range(n):
            means_of[frozenset([i])] = (m[i], m[i])
        heights = {s: ((means_of[s][0] - means_of[whole][1]) / alpha,
                      (means_of[s][1] - means_of[whole][0]) / alpha) for s in ordered}
        heights[whole] = (F(0), F(0))
    else:
        means_of = {s: (m[0], m[0]) for s in ordered}
        heights = {s: ((covariance_of[s] - root_variance) / (2 * m[0]),) * 2 for s in ordered}
    parent_of = {s: min((p for p in ordered if s < p), key=len) for s in ordered if s != whole}
    nodes = []
    for s in ordered:
        node = {"leaves": [labels[i] for i in sorted(s)],
                "variance": str(covariance_of[s]),
                "mean": interval_json(means_of[s]),
                "height_from_first_branch": interval_json(heights[s])}
        if s in parent_of:
            p = parent_of[s]
            if alpha:
                edge = (max(F(0), (means_of[s][0] - means_of[p][1]) / alpha),
                        (means_of[s][1] - means_of[p][0]) / alpha)
            else:
                edge = ((covariance_of[s] - covariance_of[p]) / (2 * m[0]),) * 2
            node["parent_leaves"] = [labels[i] for i in sorted(p)]
            node["edge_rate_time"] = interval_json(edge)
        nodes.append(node)
    distances = []
    for i in range(n):
        for j in range(i):
            if alpha:
                lo, hi = ancestor_interval(alpha, invariant, c[i][j], bits)
                d = (max(F(0), (m[i] + m[j] - 2 * hi) / alpha),
                     (m[i] + m[j] - 2 * lo) / alpha)
            else:
                d = ((v[i] + v[j] - 2 * c[i][j]) / (2 * m[0]),) * 2
            distances.append({"leaves": [labels[i], labels[j]], "rate_time": interval_json(d)})
    return {
        "status": "exact moment-system reconstruction; stochastic model assumed",
        "alpha": str(alpha), "alpha_source": "calibrated" if requested == "auto" else "supplied",
        "invariant": None if invariant is None else str(invariant),
        "root_mean": interval_json(means_of[whole]), "root_variance": str(root_variance),
        "distances": distances, "nodes": nodes, "sqrt_precision_bits": bits,
        "scope": "Proper root law; independent daughter branches; no hidden basal stem; same alpha on all edges. Integer-root-law existence is not certified.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--bits", type=int, default=80)
    args = parser.parse_args()
    print(json.dumps(reconstruct(json.loads(args.input.read_text()), args.bits), indent=2))


if __name__ == "__main__":
    main()
