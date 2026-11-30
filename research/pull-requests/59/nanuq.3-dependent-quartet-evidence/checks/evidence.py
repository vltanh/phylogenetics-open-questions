#!/usr/bin/env python3
"""Exact cut-CF evidence with e-BH; no third-party dependencies.

Input JSON: {"quartets": [names], "loci": [{name: 0|1|2, ...}, ...]}.
The map for a locus must contain precisely the planned observations. A missing entry
means that quartet is skipped. Planning may depend on previous complete loci only.
Category meanings must remain fixed within each quartet across loci.
"""
from __future__ import annotations
import argparse
import json
from fractions import Fraction
from math import factorial, log
from pathlib import Path

PAIRS = ((0, 1), (0, 2), (1, 2))


def pair_capital(a: int, b: int) -> Fraction:
    if a < 0 or b < 0:
        raise ValueError("Counts must be nonnegative")
    return Fraction(2 ** (a + b) * factorial(a) * factorial(b), factorial(a + b + 1))


def cut_evidence(counts: tuple[int, int, int] | list[int]) -> Fraction:
    if len(counts) != 3:
        raise ValueError("A quartet needs exactly three category counts")
    return min(pair_capital(counts[i], counts[j]) for i, j in PAIRS)


def ebh(evalues: dict[str, Fraction], alpha: Fraction) -> list[str]:
    if not 0 < alpha < 1:
        raise ValueError("alpha must lie strictly between zero and one")
    if any(v < 0 for v in evalues.values()):
        raise ValueError("e-values must be nonnegative")
    ordered = sorted(evalues, key=lambda q: (-evalues[q], q))
    m = len(ordered)
    kstar = max((k for k, q in enumerate(ordered, 1)
                 if alpha * k * evalues[q] >= m), default=0)
    return ordered[:kstar]


class Evidence:
    """Online exact recursion. Feed one complete locus after its plan is chosen."""
    def __init__(self, quartets: list[str]):
        if len(set(quartets)) != len(quartets) or not quartets:
            raise ValueError("Use a nonempty list of unique quartet names")
        self.counts = {q: [0, 0, 0] for q in quartets}
        self.capitals = {q: [Fraction(1)] * 3 for q in quartets}
        self.loci = 0
        self.crossed: set[str] = set()
        self._reported_budget = None

    def observe(self, locus: dict[str, int]) -> None:
        # The complete-locus plan is external, and must not depend on this locus's values.
        for q, z in locus.items():
            if q not in self.counts or type(z) is not int or z not in (0, 1, 2):
                raise ValueError(f"Invalid observed category {q}: {z}")
        for q, z in locus.items():
            n = self.counts[q]
            for k, (i, j) in enumerate(PAIRS):
                a, b = n[i], n[j]
                if z == i:
                    self.capitals[q][k] *= Fraction(2 * (a + 1), a + b + 2)
                elif z == j:
                    self.capitals[q][k] *= Fraction(2 * (b + 1), a + b + 2)
            n[z] += 1
        self.loci += 1

    def values(self) -> dict[str, Fraction]:
        return {q: min(c) for q, c in self.capitals.items()}

    def report(self, alpha: Fraction, fwer: Fraction | None = None) -> dict:
        """Report at a completed locus with levels fixed before observing any data.

        Keep alpha and fwer unchanged across calls. e-BH is valid at any one chosen
        bounded stopping time; only fwer_crossings is a cumulative-time guarantee.
        """
        budget = (alpha, fwer)
        if self._reported_budget is not None and self._reported_budget != budget:
            raise ValueError("Testing levels must remain fixed across reports")
        self._reported_budget = budget
        values = self.values()
        if fwer is not None:
            if not 0 < fwer < 1:
                raise ValueError("fwer must lie strictly between zero and one")
            m = len(values)
            self.crossed.update(q for q, e in values.items() if fwer * e >= m)
        return {
            "loci": self.loci,
            "alpha": str(alpha),
            "e_bh_noncut_quartets": ebh(values, alpha),
            "fwer_crossings": sorted(self.crossed),
            "quartets": {q: {"counts": self.counts[q], "evalue": str(e),
                             "log_evalue": log(e.numerator) - log(e.denominator)}
                         for q, e in values.items()},
        }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--alpha", default="1/20", help="fixed e-BH FDR level")
    parser.add_argument("--fwer", default=None, help="optional familywise seed-error level")
    parser.add_argument("--trace", action="store_true", help="report every completed locus")
    parser.add_argument("--stop-when-rejected", action="store_true",
                        help="stop at first locus with a nonempty e-BH rejection set")
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    state = Evidence(data["quartets"])
    alpha = Fraction(args.alpha)
    fwer = Fraction(args.fwer) if args.fwer else None
    output = None
    for locus in data["loci"]:
        state.observe(locus)
        output = state.report(alpha, fwer)
        if args.trace:
            print(json.dumps(output, sort_keys=True))
        if args.stop_when_rejected and output["e_bh_noncut_quartets"]:
            break
    if not args.trace:
        print(json.dumps(output or state.report(alpha, fwer), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
