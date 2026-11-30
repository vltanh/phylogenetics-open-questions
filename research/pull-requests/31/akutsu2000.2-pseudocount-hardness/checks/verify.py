#!/usr/bin/env python3
"""Finite regression evidence; no Lean compilation or novelty certification."""
import itertools
import json
import math
import random
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from algorithm import collapse_copies, score_key


def atom(x):
    return x * math.log(x) - x + 1 if x else 1.0


def coefficient(eps):
    return 1 - eps + (eps * math.log(eps) if eps else 0)


def ic(rows, groups, width, eps):
    n = sum(map(len, groups))
    result = []
    for j in range(width):
        ones = sum(row[s + j] == "1" for row, group in zip(rows, groups) for s in group)
        p = (1 - eps) * ones / n + eps / 2
        result.append((atom(2 * p) + atom(2 * (1 - p))) / 2)
    return math.fsum(result) / width


def le(x, y):
    assert x <= y + 3e-10 * max(1, abs(x), abs(y)), (x, y)


def run():
    counts = {"scalar_cases": 0, "replicated_alignments": 0,
              "exact_group_comparisons": 0, "optimum_replication_cases": 0,
              "transfer_cases": 0, "mass_identities": 0}
    eps_values = [0, 1e-8, 1e-5, .001, .01, .05, .1, .25, .5, .75, .9, .99, 1]
    u_values = [0, 1e-8, 1e-4, .01, .1, .25, .5, .75, 1, 1.5, 2, 10, 100, 1e6]
    for eps, u in itertools.product(eps_values, u_values):
        f = atom(eps + (1 - eps) * u)
        le(coefficient(eps) * atom(u), f)
        le(f, (1 - eps) * atom(u))
        le(1 - 2 * math.sqrt(eps), coefficient(eps))
        counts["scalar_cases"] += 1
    words = ["".join(x) for x in itertools.product("01", repeat=3)]
    masses = [Fraction(0), Fraction(1, 2), Fraction(2)]
    row_sets = list(itertools.combinations_with_replacement(words, 3))
    for rows in row_sets:
        originals = [[list([s]) for s in choice] for choice in itertools.product(range(2), repeat=3)]
        pure_opt = max(ic(rows, g, 2, 0) for g in originals)
        for alpha in masses:
            eps = float(alpha / (6 + alpha))
            smooth_opt = max(ic(rows, g, 2, eps) for g in originals)
            clone_opt = 0.0
            for flat in itertools.product(range(2), repeat=6):
                groups = [list(flat[2*i:2*i+2]) for i in range(3)]
                before = ic(rows, groups, 2, eps)
                clone_opt = max(clone_opt, before)
                result = collapse_copies(rows, groups, 2, alpha)
                rounded = [[s] for s in result["starts"]]
                le(before, ic(rows, rounded, 2, eps))
                assert result["final_key"] >= result["initial_key"]
                assert result["score_evaluations"] <= 6
                counts["replicated_alignments"] += 1
                counts["exact_group_comparisons"] += len(result["steps"])
                for eta in (0.0, .25, .5, 1.0):
                    if before + 1e-12 >= (1 - eta) * smooth_opt:
                        le((1 - eta) * coefficient(eps) * pure_opt,
                           (1 - eps) * ic(rows, rounded, 2, 0))
                        counts["transfer_cases"] += 1
            le(clone_opt, smooth_opt)
            le(smooth_opt, clone_opt)
            counts["optimum_replication_cases"] += 1
    for alpha in masses + [Fraction(3, 7), Fraction(17, 3)]:
        for n in range(1, 20):
            eps = alpha / (n + alpha)
            for k in range(n + 1):
                q = Fraction(1, 2)
                assert (k + alpha*q) / (n + alpha) == (1-eps)*Fraction(k,n) + eps*q
                counts["mass_identities"] += 1
            for delta in [Fraction(1, 8), Fraction(1, 3), Fraction(1, 2), Fraction(1)]:
                r = max(1, math.ceil(16 * alpha / delta**2))
                assert alpha / (n*r + alpha) <= delta**2 / 16
    report = {"status": "passed", "counts": counts,
              "scope": "All binary length-3 row multisets of size 3, width 2, two independent copies, masses 0, 1/2, 2; scalar grid and exact rational mass checks.",
              "not_run": ["Lean compilation", "kernel checking", "Comparator", "NanoDa"],
              "warning": "Finite and numerical checks support the proof draft; they are not a proof of the infinite theorems."}
    (ROOT / "checks/results.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    run()
