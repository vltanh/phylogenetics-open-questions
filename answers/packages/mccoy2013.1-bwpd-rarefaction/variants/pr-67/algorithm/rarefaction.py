#!/usr/bin/env python3
"""Exact rarefaction probabilities and deterministic BWPD moments.

Python 3.10+, standard library only. Probabilities and integer-power scores use
Fraction. Noninteger powers are evaluated in floating point, not certified
interval arithmetic. Runtime counts arithmetic operations, not integer bit cost.

Input: observed taxon counts, rooted-tree descendant sets, branch lengths,
sample_size and theta. No read-level population expansion is required.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import json
from math import comb
from pathlib import Path
from typing import Callable, Mapping

Number = Fraction | float
Score = Callable[[int], Number]


def choose(n: int, k: int) -> int:
    return comb(n, k) if 0 <= k <= n else 0


@lru_cache(maxsize=256)
def hypergeom(n: int, d: int, m: int) -> tuple[tuple[int, Fraction], ...]:
    """Support-sized probability recurrence; no floating point or resampling."""
    if not 0 <= d <= n or not 0 <= m <= n:
        raise ValueError("Require 0 <= d,m <= n")
    lo, hi = max(0, m - (n - d)), min(d, m)
    p = Fraction(comb(d, lo) * comb(n - d, m - lo), comb(n, m))
    terms = []
    for k in range(lo, hi + 1):
        terms.append((k, p))
        if k < hi:
            p *= Fraction((d - k) * (m - k), (k + 1) * (n - d - m + k + 1))
    return tuple(terms)


def expectation(n: int, d: int, m: int, score: Score) -> Number:
    return sum((p * score(k) for k, p in hypergeom(n, d, m)), Fraction(0))


def three_cells(a: int, b: int, c: int, m: int):
    """Yield (i,j,p), third count m-i-j. At most (m+1)^2 terms.

    Stream rows: the variance path does not cache an O(m^2) table.
    """
    if min(a, b, c, m) < 0 or m > a + b + c:
        raise ValueError("Invalid three-cell sample")
    den = comb(a + b + c, m)
    for i in range(max(0, m - b - c), min(a, m) + 1):
        lo, hi = max(0, m - i - c), min(b, m - i)
        p = Fraction(comb(a, i) * comb(b, lo) * comb(c, m - i - lo), den)
        for j in range(lo, hi + 1):
            yield i, j, p
            if j < hi:
                p *= Fraction((b - j) * (m - i - j), (j + 1) * (c - m + i + j + 1))


def balance_score(theta: Fraction | int | float, m: int) -> Score:
    theta = Fraction(theta)
    if theta < 0 or m < 0:
        raise ValueError("The public BWPD interface requires theta >= 0 and m >= 0")

    def score(k: int) -> Number:
        if not 0 <= k <= m:
            raise ValueError("Split count outside sample")
        if k == 0 or k == m:
            return Fraction(0)
        x = Fraction(2 * min(k, m - k), m)
        if theta.denominator == 1:
            return x ** theta.numerator
        return float(x) ** float(theta)

    return score


def balance_tails(n: int, d: int, m: int) -> tuple[Fraction, ...]:
    """P(min(K,m-K)>r), computed once and reusable for all exponents."""
    mass = [Fraction(0) for _ in range(m // 2 + 1)]
    for k, p in hypergeom(n, d, m):
        mass[min(k, m - k)] += p
    tails = [Fraction(0) for _ in mass]
    running = Fraction(0)
    for r in reversed(range(len(mass))):
        tails[r] = running
        running += mass[r]
    return tuple(tails)


def expectation_from_tails(tails: tuple[Fraction, ...], h: Score) -> Number:
    if h(0) != 0:
        raise ValueError("This zero-baseline transform requires h(0)=0")
    return sum((p * (h(r + 1) - h(r)) for r, p in enumerate(tails)), Fraction(0))


@dataclass(frozen=True)
class Edge:
    descendants: frozenset[str]
    length: Fraction


def _mass(counts: Mapping[str, int], labels: frozenset[str]) -> int:
    return sum(counts[x] for x in labels)


def joint_moment(counts: Mapping[str, int], left: Edge, right: Edge,
                 m: int, f: Score, g: Score) -> Number:
    """Two rooted-tree clades must be nested or disjoint."""
    a, b, n = left.descendants, right.descendants, sum(counts.values())
    if a <= b:
        sizes = _mass(counts, a), _mass(counts, b - a), n - _mass(counts, b)
        return sum((p * f(i) * g(i + j) for i, j, p in three_cells(*sizes, m)), Fraction(0))
    if b <= a:
        return joint_moment(counts, right, left, m, g, f)
    if a.isdisjoint(b):
        sizes = _mass(counts, a), _mass(counts, b), n - _mass(counts, a | b)
        return sum((p * f(i) * g(j) for i, j, p in three_cells(*sizes, m)), Fraction(0))
    raise ValueError("Crossing descendant sets do not describe a rooted-tree clade family")


def moments(counts: Mapping[str, int], edges: list[Edge], m: int,
            theta: Fraction | int | float, with_variance: bool = False) -> dict[str, Number]:
    if any(not isinstance(v, int) or v < 0 for v in counts.values()):
        raise ValueError("Population counts must be nonnegative integers")
    n = sum(counts.values())
    if not 1 <= m <= n:
        raise ValueError("Require 1 <= sample_size <= observed population size")
    labels = frozenset(counts)
    if any(not e.descendants <= labels or e.length < 0 for e in edges):
        raise ValueError("Edges need known descendants and nonnegative lengths")
    score = balance_score(theta, m)
    sizes = [_mass(counts, e.descendants) for e in edges]
    means = [expectation(n, d, m, score) for d in sizes]
    result = {"mean": sum((e.length * x for e, x in zip(edges, means)), Fraction(0))}
    if with_variance:
        var = sum((e.length ** 2 * (expectation(n, d, m, lambda k: score(k) ** 2) - x ** 2)
                   for e, d, x in zip(edges, sizes, means)), Fraction(0))
        for i, j in combinations(range(len(edges)), 2):
            joint = joint_moment(counts, edges[i], edges[j], m, score, score)
            var += 2 * edges[i].length * edges[j].length * (joint - means[i] * means[j])
        result["variance"] = var
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--variance", action="store_true")
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    edges = [Edge(frozenset(e["descendants"]), Fraction(str(e["length"]))) for e in data["edges"]]
    answer = moments(data["counts"], edges, data["sample_size"],
                     Fraction(str(data.get("theta", 1))), args.variance)
    serial = {k: ({"exact": str(v), "decimal": float(v)} if isinstance(v, Fraction)
                  else {"decimal": v, "evaluation": "noninteger powers in floating point"})
              for k, v in answer.items()}
    print(json.dumps(serial, indent=2))


if __name__ == "__main__":
    main()
