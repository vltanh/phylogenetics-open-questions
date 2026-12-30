#!/usr/bin/env python3
"""Independent labelled-subset enumeration checks; no Monte Carlo tests.

Run from the question directory: python3 checks/verify_covariance.py
The reference implementation enumerates subsets, whereas the algorithm uses
binomial recurrences. Rational tests compare exact Fractions.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from math import isclose
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "algorithm"))
from rarefaction import (Edge, balance_score, balance_tails, choose, expectation,
                        expectation_from_tails, hypergeom, moments, three_cells)


def subsets(n, m):
    return list(map(frozenset, combinations(range(n), m)))


def main():
    checked = Counter()
    for n in range(0, 9):
        for m in range(n + 1):
            samples = subsets(n, m)
            den = len(samples)
            for d in range(n + 1):
                hist = Counter(len(S & frozenset(range(d))) for S in samples)
                target = {k: Fraction(v, den) for k, v in hist.items()}
                assert dict(hypergeom(n, d, m)) == target
                assert sum(target.values()) == 1
                for k in range(m + 1):
                    assert target.get(k, 0) == Fraction(choose(d, k) * choose(n - d, m - k), den)
                for theta in (0, 1, 2, 3):
                    f = balance_score(theta, m)
                    direct = sum((f(len(S & frozenset(range(d)))) for S in samples), Fraction(0)) / den
                    assert expectation(n, d, m, f) == direct
                    h = lambda r, t=theta: Fraction(0) if r == 0 or m == 0 else Fraction(2 * r, m) ** t
                    assert expectation_from_tails(balance_tails(n, d, m), h) == direct
                    checked["exact_bwpd_and_tail_means"] += 1
                for f in (lambda k: Fraction(k * k - 3 * k + 1), lambda k: Fraction((-1)**k, k + 1)):
                    direct = sum((f(len(S & frozenset(range(d)))) for S in samples), Fraction(0)) / den
                    assert expectation(n, d, m, f) == direct
                    checked["arbitrary_score_means"] += 1
                checked["hypergeometric_histograms"] += 1
            for a in range(n + 1):
                for b in range(n - a + 1):
                    c = n - a - b
                    A, B = frozenset(range(a)), frozenset(range(a, a + b))
                    hist = Counter((len(S & A), len(S & B)) for S in samples)
                    target = {ij: Fraction(v, den) for ij, v in hist.items()}
                    got = {(i, j): p for i, j, p in three_cells(a, b, c, m)}
                    assert got == target
                    assert sum(got.values()) == 1
                    checked["three_cell_histograms"] += 1
    fixture = json.loads((ROOT / "algorithm/example.json").read_text())
    counts = fixture["counts"]
    edges = [Edge(frozenset(e["descendants"]), Fraction(e["length"])) for e in fixture["edges"]]
    labels = [taxon for taxon, c in counts.items() for _ in range(c)]
    n = len(labels)
    for m in range(1, n + 1):
        samples = subsets(n, m)
        for theta in (0, 1, 2, Fraction(1, 2), Fraction(1, 4)):
            f = balance_score(theta, m)
            values = [sum((e.length * f(sum(labels[i] in e.descendants for i in S)) for e in edges),
                          Fraction(0)) for S in samples]
            avg = sum(values, Fraction(0)) / len(values)
            var = sum(((v - avg)**2 for v in values), Fraction(0)) / len(values)
            answer = moments(counts, edges, m, theta, with_variance=True)
            if Fraction(theta).denominator == 1:
                assert answer == {"mean": avg, "variance": var}
                checked["exact_tree_mean_variance"] += 1
            else:
                assert isclose(answer["mean"], avg, rel_tol=1e-12, abs_tol=1e-12)
                assert isclose(answer["variance"], var, rel_tol=1e-12, abs_tol=1e-12)
                checked["floating_noninteger_tree_mean_variance"] += 1
    result = {"status": "passed", "method": "exhaustive labelled subsets, no random sampling",
              "max_population_for_tables": 8, "counts": dict(checked),
              "example": {k: str(v) for k, v in moments(counts, edges, 3, 1, True).items()},
              "script_invokes_lean": False}
    print(json.dumps(result, indent=2))
    (ROOT / "checks/covariance-results.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
