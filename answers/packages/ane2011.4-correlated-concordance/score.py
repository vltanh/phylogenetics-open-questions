#!/usr/bin/env python3
"""Exact collapsed refresh-Dirichlet prior for a proposed gene-tree assignment.

Arithmetic uses fractions. Complexity O(m^2) arithmetic operations for one
assignment and optional clade mixture, not a bit-complexity bound and not a
polynomial algorithm summing over every possible assignment of uncertain trees.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction as F
import json
from typing import Iterable


def rising(x: F, n: int) -> F:
    ans = F(1)
    for i in range(n):
        ans *= x + i
    return ans


def rising_prefix(x: F, degree: int) -> list[F]:
    out = [F(1)]
    for k in range(degree):
        out.append(out[-1] * (x + k))
    return out


def convolve(p: list[F], q: list[F]) -> list[F]:
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i + j] += x * y
    return out


def compile_columns(trees: list[str], persistence: list[F]) -> dict[str, list[F]]:
    """Collect actual chronological copy/refresh factors by destination tree."""
    if not trees:
        raise ValueError("at least one locus is required")
    if len(persistence) != len(trees) - 1:
        raise ValueError("persistence must have one entry per consecutive pair")
    if any(not F(0) <= r <= F(1) for r in persistence):
        raise ValueError("persistence must lie in [0,1]")
    out: dict[str, list[F]] = {trees[0]: [F(0), F(1)]}
    for old, new, r in zip(trees, trees[1:], persistence):
        p = out.setdefault(new, [F(1)])
        out[new] = convolve(p, [r if old == new else F(0), 1 - r])
    return out


def transformed_columns(columns: dict[str, list[F]], alpha: dict[str, F]):
    return {
        t: [v * r for v, r in zip(p, rising_prefix(alpha[t], len(p)-1))]
        for t, p in columns.items()
    }


def product(polys: Iterable[list[F]]) -> list[F]:
    ans = [F(1)]
    for p in polys:
        ans = convolve(ans, p)
    return ans


def score(trees: list[str], persistence: list[F], alpha: dict[str, F],
          concentration: F, clade: set[str] | None = None,
          clade_mass: F | None = None) -> dict:
    columns = compile_columns(trees, persistence)
    if concentration <= 0:
        raise ValueError("concentration must be positive")
    if any(t not in alpha or alpha[t] <= 0 for t in columns):
        raise ValueError("every visited tree needs a positive Dirichlet mass")
    if sum((alpha[t] for t in columns), F(0)) > concentration:
        raise ValueError("visited masses cannot exceed total concentration")
    q = transformed_columns(columns, alpha)
    merged = product(q.values())
    denominators = rising_prefix(concentration, len(trees))
    refresh_weights = [v / denominators[k] for k, v in enumerate(merged)]
    evidence = sum(refresh_weights, F(0))
    ans = {"assignment_prior": evidence,
           "refresh_count_posterior": None if evidence == 0 else {
               k: w / evidence for k, w in enumerate(refresh_weights) if w}}
    if clade is None:
        return ans
    if clade_mass is None or not 0 <= clade_mass <= concentration:
        raise ValueError("clade_mass must lie between zero and concentration")
    if sum((alpha[t] for t in columns if t in clade), F(0)) > clade_mass:
        raise ValueError("visited clade mass exceeds total clade mass")
    if sum((alpha[t] for t in columns if t not in clade), F(0)) > concentration-clade_mass:
        raise ValueError("visited complement mass exceeds total complement mass")
    if evidence == 0:
        ans["clade_posterior"] = None
        return ans
    if clade_mass in (0, concentration):
        ans["clade_posterior"] = {"atom": F(int(clade_mass == concentration))}
        return ans
    u = product(q[t] for t in q if t in clade)
    v = product(q[t] for t in q if t not in clade)
    mixture = []
    for a, x in enumerate(u):
        for b, y in enumerate(v):
            w = x * y / denominators[a+b] / evidence
            if w:
                mixture.append({"weight": w, "alpha": clade_mass+a,
                                "beta": concentration-clade_mass+b,
                                "clade_refreshes": a, "other_refreshes": b})
    ans["clade_posterior"] = {"beta_mixture": mixture}
    ans["clade_mean"] = sum((w["weight"] * w["alpha"] / (w["alpha"]+w["beta"])
                             for w in mixture), F(0))
    ans["clade_second_moment"] = sum((w["weight"] * rising(w["alpha"],2) /
                                      rising(w["alpha"]+w["beta"],2)
                                      for w in mixture), F(0))
    ans["clade_variance"] = ans["clade_second_moment"] - ans["clade_mean"]**2
    return ans


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON example/input file")
    args = parser.parse_args()
    with open(args.input) as f:
        d = json.load(f)
    result = score(d["trees"], list(map(F, d["persistence"])),
                   {t:F(x) for t,x in d["alpha"].items()}, F(d["concentration"]),
                   None if "clade" not in d else set(d["clade"]),
                   None if "clade_mass" not in d else F(d["clade_mass"]))
    print(json.dumps(result, indent=2, default=str))


if __name__ == "__main__":
    main()
