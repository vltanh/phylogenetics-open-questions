#!/usr/bin/env python3
"""Exact calibration polynomials for fixed overlapping DNA word features.

All polynomial coefficients and bisection endpoints use fractions.Fraction.
The final logarithm converting rho to substitutions/site is floating point.
The tool estimates a population moment; one sequence pair need not concentrate.
"""
from __future__ import annotations
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, log
import json

BASES = "ACGT"


def words(k):
    return product(range(4), repeat=k)


def sign(a, b):
    return -1 if (a & b).bit_count() % 2 else 1


def character(a, x):
    ans = 1
    for c, d in zip(a, x):
        ans *= sign(c, d)
    return ans


def walsh_transform(table, k):
    """Normalized tensor Walsh transform, O(k 4^k d) rational operations."""
    size = 4 ** k
    if len(table) != size:
        raise ValueError("The feature table must have one row per DNA k-mer.")
    d = len(table[0]) if table else 0
    if any(len(row) != d for row in table):
        raise ValueError("Feature rows must have equal dimension.")
    values = [[F(x) for x in row] for row in table]
    step = 1
    for _ in range(k):
        for start in range(0, size, step * 4):
            for offset in range(step):
                old = [values[start + offset + a * step][:] for a in range(4)]
                for a in range(4):
                    values[start + offset + a * step] = [
                        sum(sign(a, b) * old[b][z] for b in range(4)) / 4
                        for z in range(d)
                    ]
        step *= 4
    return {a: v for a, v in zip(words(k), values)}


def feature_coefficients(table, k, windows):
    """Compute A[0..k] by trimmed-pattern overlap, independent of sequence length.

    table[w] is the vector feature of word w, in lexicographic A,C,G,T order.
    The constant Fourier coefficient is ignored: A[0]=0 by convention.
    Work after the transform is O(d k 4^k), with no loop over windows.
    """
    if k < 1 or windows < 1:
        raise ValueError("k and the number of windows must be positive.")
    theta = walsh_transform(table, k)
    groups = defaultdict(dict)
    for a, vector in theta.items():
        occupied = [j for j, x in enumerate(a) if x]
        if not occupied:
            continue
        left, right = occupied[0], occupied[-1] + 1
        groups[a[left:right]][left] = vector
    coefficients = [F(0) for _ in range(k + 1)]
    for shape, pads in groups.items():
        degree = sum(x != 0 for x in shape)
        for left, a in pads.items():
            for right, b in pads.items():
                overlap = max(0, windows - abs(left - right))
                coefficients[degree] += overlap * sum(x*y for x, y in zip(a, b))
    assert all(a >= 0 for a in coefficients), "Overlap quadratic form must be PSD."
    return coefficients


def ball_eigenvalue(k, radius, degree):
    """Integer Hamming-ball eigenvalue: cumulative q=4 Krawtchouk polynomial."""
    return sum(
        (-1)**s * 3**(d-s) * comb(degree, s) * comb(k-degree, d-s)
        for d in range(radius + 1)
        for s in range(max(0, d-(k-degree)), min(degree, d) + 1)
    )


def mismatch_coefficients(k, radius, windows):
    if k < 1 or windows < 1 or not 0 <= radius <= k:
        raise ValueError("Require k>=1, windows>=1 and 0<=radius<=k.")
    return [F(0)] + [
        F(windows * comb(k, j) * 3**j * ball_eigenvalue(k, radius, j)**2, 4**k)
        for j in range(1, k + 1)
    ]


def moment(coefficients, rho):
    rho = F(rho)
    return 2 * sum(a * (1-rho**r) for r, a in enumerate(coefficients) if r)


def invert(coefficients, value, iterations=64):
    """Exact rational rho interval, or an explicit out-of-range diagnostic."""
    value = F(value)
    if iterations < 0 or any(a < 0 for a in coefficients):
        raise ValueError("Nonnegative coefficients and iteration count required.")
    saturation = moment(coefficients, 0)
    if saturation == 0:
        return {"status": "no_signal", "rho_interval": [F(0), F(1)]}
    if not 0 <= value <= saturation:
        return {"status": "outside_model_moment_range", "range": [F(0), saturation]}
    lo, hi = F(0), F(1)
    for _ in range(iterations):
        mid = (lo + hi) / 2
        if moment(coefficients, mid) >= value:
            lo = mid
        else:
            hi = mid
    return {"status": "bracketed", "rho_interval": [lo, hi]}


def mismatch_profile(sequence, k, radius):
    if k < 1 or not 0 <= radius <= k:
        raise ValueError("Require k>=1 and 0<=radius<=k.")
    sequence = sequence.upper()
    if set(sequence) - set(BASES) or len(sequence) < k:
        raise ValueError("Use unambiguous DNA strings of length at least k.")
    encoded = tuple(BASES.index(x) for x in sequence)
    counts = Counter(encoded[i:i+k] for i in range(len(sequence)-k+1))
    profile = Counter()
    for word, count in counts.items():
        for changes in range(radius + 1):
            for positions in combinations(range(k), changes):
                choices = [[x for x in range(4) if x != word[p]] for p in positions]
                for replacements in product(*choices):
                    neighbor = list(word)
                    for p, x in zip(positions, replacements):
                        neighbor[p] = x
                    profile[tuple(neighbor)] += count
    return profile


def profile_distance(x, y, k, radius):
    if len(x) != len(y):
        raise ValueError("The calibration theorem requires equal sequence lengths.")
    a, b = mismatch_profile(x, k, radius), mismatch_profile(y, k, radius)
    aa, bb = sum(v*v for v in a.values()), sum(v*v for v in b.values())
    ab = sum(v*b.get(w, 0) for w, v in a.items())
    return {"Sxx": aa, "Syy": bb, "Sxy": ab, "squared_distance": aa + bb - 2*ab}


def json_safe(value):
    if isinstance(value, F):
        return str(value)
    if isinstance(value, dict):
        return {k: json_safe(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [json_safe(v) for v in value]
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--k", type=int, required=True)
    parser.add_argument("--radius", type=int, default=1)
    parser.add_argument("--length", type=int)
    parser.add_argument("--moment", help="Observed/averaged squared profile distance, exact rational")
    parser.add_argument("--x", help="First DNA string (optional)")
    parser.add_argument("--y", help="Second DNA string (optional)")
    parser.add_argument("--iterations", type=int, default=64)
    args = parser.parse_args()
    observed = None
    if args.x is not None or args.y is not None:
        if args.x is None or args.y is None:
            parser.error("--x and --y must be supplied together")
        observed = profile_distance(args.x, args.y, args.k, args.radius)
        length, value = len(args.x), observed["squared_distance"]
    else:
        if args.length is None:
            parser.error("Supply --length, or both --x and --y")
        length, value = args.length, args.moment
    coefficients = mismatch_coefficients(args.k, args.radius, length-args.k+1)
    out = {"status": "coefficients_only", "coefficients": coefficients,
           "maximum_population_moment": moment(coefficients, 0),
           "model": "fixed-length iid uniform DNA, equal-input substitution, fixed features",
           "inference_boundary": "Population moment calibration; a single pair has no consistency guarantee."}
    if observed is not None:
        out["scores"] = observed
    if value is not None:
        out.update(invert(coefficients, value, args.iterations))
        if out["status"] == "bracketed":
            lo, hi = out["rho_interval"]
            out["substitutions_per_site_interval_approx"] = [
                -0.75*log(float(hi)) if hi else "infinity",
                -0.75*log(float(lo)) if lo else "infinity"]
    print(json.dumps(json_safe(out), indent=2))


if __name__ == "__main__":
    main()
