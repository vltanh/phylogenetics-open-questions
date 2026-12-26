#!/usr/bin/env python3
"""Exact reference counter and population transform for fixed-start mismatch survival.

This is a quadratic all-pairs reference implementation.  It is not a statistical
consistency claim or a production replacement for SlopeTree's indexed matching.
"""
from __future__ import annotations

import argparse
from collections import deque
from fractions import Fraction as Q
import json
from math import comb
from pathlib import Path


def count_pair(left: str, right: str, maximum: int, budget: int) -> list[int]:
    """Count all starts with a complete `maximum`-symbol window at every length.

    Scan each diagonal backwards.  The next budget+1 mismatches determine the
    first forbidden comparison, so each symbol-pair is visited only once.
    """
    if maximum < 1 or budget < 0:
        raise ValueError("maximum must be positive and budget nonnegative")
    n, m = len(left), len(right)
    histogram = [0] * (maximum + 1)
    if n < maximum or m < maximum:
        return histogram
    for diagonal in range(-n + 1, m):
        low = max(0, -diagonal)
        high = min(n - 1, m - 1 - diagonal)
        mismatches: deque[int] = deque()
        for i in range(high, low - 1, -1):
            j = i + diagonal
            if left[i] != right[j]:
                mismatches.appendleft(i)
                if len(mismatches) > budget + 1:
                    mismatches.pop()
            if i + maximum <= n and j + maximum <= m:
                stop = mismatches[-1] - i if len(mismatches) == budget + 1 else maximum
                histogram[min(stop, maximum)] += 1
    counts = histogram[:]
    for k in range(maximum - 1, -1, -1):
        counts[k] += counts[k + 1]
    return counts


def brute_pair(left: str, right: str, maximum: int, budget: int) -> list[int]:
    counts = [0] * (maximum + 1)
    for i in range(max(0, len(left) - maximum + 1)):
        for j in range(max(0, len(right) - maximum + 1)):
            mismatches = 0
            counts[0] += 1
            for k in range(1, maximum + 1):
                mismatches += left[i + k - 1] != right[j + k - 1]
                if mismatches <= budget:
                    counts[k] += 1
    return counts


def count_collections(left: list[str], right: list[str], maximum: int, budget: int) -> list[int]:
    total = [0] * (maximum + 1)
    for first in left:
        for second in right:
            total = [x + y for x, y in zip(total, count_pair(first, second, maximum, budget))]
    return total


def transform(counts: list[int | Q], budget: int, background: Q) -> tuple[list[Q], list[Q]]:
    if budget < 0 or len(counts) < budget + 3:
        raise ValueError("need at least budget+3 survival values")
    normalized = [Q(counts[n + budget] - counts[n + budget + 1], comb(n + budget, budget))
                  for n in range(len(counts) - budget - 1)]
    moments = [normalized[n + 1] - background * normalized[n]
               for n in range(len(normalized) - 1)]
    return normalized, moments


def survival_probability(length: int, budget: int, p: Q) -> Q:
    return sum((Q(comb(length, j)) * (1 - p) ** j * p ** (length - j)
                for j in range(min(length, budget) + 1)), Q(0))


def population_curve(maximum: int, budget: int, background: Q, background_mass: Q,
                     components: list[tuple[Q, Q]], perfect_mass: Q = Q(0)) -> list[Q]:
    return [background_mass * survival_probability(k, budget, background) + perfect_mass +
            sum((mass * survival_probability(k, budget, p) for p, mass in components), Q(0))
            for k in range(maximum + 1)]


def rational_prony(moments: list[Q], components: int) -> list[tuple[Q, Q]]:
    """Recover rational nodes and transformed weights from exact moments.

    SymPy is optional.  This helper refuses nonrational or nonunique factorizations;
    it does not quietly replace algebraic roots with floating-point estimates.
    """
    import sympy as sp
    s = components
    if s < 1 or len(moments) < 2 * s:
        raise ValueError("need a positive component count and at least 2s moments")
    values = [sp.Rational(x.numerator, x.denominator) for x in moments]
    hankel = sp.Matrix([[values[i + j] for j in range(s)] for i in range(s)])
    coefficients = hankel.inv() * sp.Matrix([-values[i + s] for i in range(s)])
    x = sp.Symbol("x")
    polynomial = sp.Poly(x ** s + sum(coefficients[j] * x ** j for j in range(s)), x)
    roots = sp.polys.polytools.ground_roots(polynomial)
    if len(roots) != s or any(multiplicity != 1 for multiplicity in roots.values()):
        raise ValueError("the exact polynomial does not have s distinct rational roots")
    nodes = sorted(roots)
    vandermonde = sp.Matrix([[node ** k for node in nodes] for k in range(s)])
    weights = vandermonde.inv() * sp.Matrix(values[:s])
    answer = [(Q(int(node.p), int(node.q)), Q(int(weight.p), int(weight.q)))
              for node, weight in zip(nodes, weights)]
    if any(sum((weight * node ** k for node, weight in answer), Q(0)) != moments[k]
           for k in range(len(moments))):
        raise ValueError("recovered mixture fails the supplied exact moment certificate")
    return answer


def read_fasta(path: Path) -> list[str]:
    records, current = [], []
    for line in path.read_text().splitlines():
        if line.startswith(">"):
            if current:
                records.append("".join(current).upper())
                current = []
        elif line.strip():
            current.append(line.strip())
    if current:
        records.append("".join(current).upper())
    return records


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("left", type=Path)
    parser.add_argument("right", type=Path)
    parser.add_argument("--maximum", type=int, required=True)
    parser.add_argument("--budget", type=int, default=1)
    parser.add_argument("--alphabet-size", type=int, default=4)
    args = parser.parse_args()
    if args.alphabet_size < 2:
        parser.error("alphabet size must be at least two")
    counts = count_collections(read_fasta(args.left), read_fasta(args.right),
                               args.maximum, args.budget)
    raw, moments = transform(counts, args.budget, Q(1, args.alphabet_size))
    result = {"status": "empirical counts; no population or confidence claim",
              "fixed_start_pairs": counts[0], "survival_counts": counts,
              "normalized_exits": list(map(str, raw)), "moments": list(map(str, moments))}
    if len(moments) >= 2 and moments[0] > 0:
        result["one_component_candidate"] = str(moments[1] / moments[0])
    if len(moments) >= 3:
        result["empirical_determinant"] = str(moments[0] * moments[2] - moments[1] ** 2)
        result["determinant_note"] = "Population zero/positivity theorem is not a finite-sample test."
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
