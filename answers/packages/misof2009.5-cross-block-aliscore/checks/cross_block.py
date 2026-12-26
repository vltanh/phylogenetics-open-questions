#!/usr/bin/env python3
"""Exact deterministic aggregation of supplied alignment pair profiles.

This implements the cross-block selection documented by ALISCORE v2 -o,
with its standard median and the arithmetic-mean alternative used by
AliGROOVE. It does not recreate either program's Monte Carlo pair scorer.
"""
from __future__ import annotations
import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path


def rational(x):
    if isinstance(x, bool) or not isinstance(x, (int, str)):
        raise ValueError("Scores must be integer or exact rational strings, not floats")
    value = Fraction(x)
    if not -1 <= value <= 1:
        raise ValueError("Normalized profile scores must lie in [-1,1]")
    return value


def median(values):
    if not values:
        raise ValueError("A median needs at least one comparison")
    ordered = sorted(values)
    n = len(ordered)
    return (ordered[(n - 1) // 2] + ordered[n // 2]) / 2


def mean(values):
    if not values:
        raise ValueError("A mean needs at least one comparison")
    return sum(values, Fraction()) / len(values)


def expanded_mean(matrix, m, n):
    """Literal enumeration, used as an independent test oracle."""
    return mean([matrix[i][j] for i in range(len(m)) for _ in range(m[i])
                 for j in range(len(n)) for _ in range(n[j])])


def raw_clone_mean(matrix, m, n):
    return sum((m[i] * n[j] * matrix[i][j] for i in range(len(m))
                for j in range(len(n))), Fraction()) / (sum(m) * sum(n))


def inverse_clone_mean(matrix, m, n):
    """Each of m_i n_j literal pairs receives weight 1/(m_i n_j)."""
    a, b = len(m), len(n)
    if not a or not b or min(m) < 1 or min(n) < 1:
        raise ValueError("Nonempty blocks and positive integer multiplicities required")
    return sum((matrix[i][j] / (m[i] * n[j])
                for i in range(a) for _ in range(m[i])
                for j in range(b) for _ in range(n[j])), Fraction()) / (a * b)


def aggregate(data):
    A, B = data["blocks"]["A"], data["blocks"]["B"]
    if not A or not B or any(not isinstance(x, str) or not x for x in A + B):
        raise ValueError("Both blocks must contain nonempty taxon identifiers")
    if len(set(A)) != len(A) or len(set(B)) != len(B) or set(A) & set(B):
        raise ValueError("Taxa must be unique and the two blocks disjoint")
    taxa = set(A) | set(B)
    profiles = {}
    length = None
    for entry in data["pair_profiles"]:
        x, y = entry["left"], entry["right"]
        if x == y or x not in taxa or y not in taxa:
            raise ValueError("Every profile must compare distinct taxa in the specified blocks")
        key = frozenset((x, y))
        if key in profiles:
            raise ValueError("Duplicate or reversed duplicate pair profile")
        values = tuple(rational(v) for v in entry["scores"])
        if not values:
            raise ValueError("Profiles must have positive length")
        length = len(values) if length is None else length
        if len(values) != length:
            raise ValueError("All pair profiles must have the same length")
        profiles[key] = values
    selected = []
    for x in A:
        for y in B:
            key = frozenset((x, y))
            if key not in profiles:
                raise ValueError(f"Missing required cross-block pair {x!r}, {y!r}")
            selected.append((x, y, profiles[key]))
    classes = data.get("classes", {x: x for x in taxa})
    if any(x not in classes for x in taxa):
        raise ValueError("A class identifier is needed for every taxon")
    if any(not isinstance(classes[x], str) or not classes[x] for x in taxa):
        raise ValueError("Class identifiers must be nonempty strings")
    acount = Counter(classes[x] for x in A)
    bcount = Counter(classes[x] for x in B)
    representatives = {}
    for x, y, values in selected:
        key = (classes[x], classes[y])
        if key in representatives and representatives[key] != values:
            raise ValueError("Declared score clones disagree; inverse weighting theorem does not apply")
        representatives[key] = values
    sites = []
    for k in range(length):
        values = [p[k] for _, _, p in selected]
        mu, med = mean(values), median(values)
        weighted = sum((p[k] / (acount[classes[x]] * bcount[classes[y]])
                        for x, y, p in selected), Fraction()) / (len(acount) * len(bcount))
        class_mu = mean([p[k] for p in representatives.values()])
        if weighted != class_mu:
            raise AssertionError("Internal class-weight normalization mismatch")
        sites.append({"site": k + 1, "cross_mean": str(mu), "cross_median": str(med),
                      "mean_negative": mu < 0, "median_negative": med < 0,
                      "class_mean": str(class_mu), "inverse_weighted_mean": str(weighted)})
    return {"method": "documented cross-block aggregation of supplied profiles",
            "pair_scorer": "external; no Monte Carlo calibration asserted",
            "selected_pair_count": len(selected),
            "ignored_within_pair_count": len(profiles) - len(selected),
            "classes_A": len(acount), "classes_B": len(bcount), "sites": sites}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    try:
        result = aggregate(json.loads(args.input.read_text()))
    except (KeyError, ValueError, TypeError) as exc:
        parser.error(str(exc))
    output = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(output)
    else:
        print(output, end="")


if __name__ == "__main__":
    main()
