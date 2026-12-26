#!/usr/bin/env python3
"""Exact endpoint-compressed noncollinear anchoring, with rational scores.

All input genomes are signed permutations of the same markers 1,...,n.
The first genome fixes the reference order and strand normalization.  A
nonnegative threshold is applied to maximal retained collinear blocks.
No external solver is needed.  --lp exports a compact exact binary model.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
import json
from math import lcm
from pathlib import Path
from typing import Iterable


@dataclass(frozen=True)
class Model:
    genomes: tuple[tuple[int, ...], ...]
    weight: tuple[Fraction, ...]
    position: tuple[tuple[int, ...], ...]
    strand: tuple[tuple[int, ...], ...]
    labels: tuple[int, ...]

    @property
    def n(self) -> int:
        return len(self.weight)

    @classmethod
    def from_dict(cls, data: dict) -> "Model":
        genomes = tuple(tuple(row) for row in data["genomes"])
        if not genomes:
            raise ValueError("At least one genome is required")
        n = len(genomes[0])
        universe = set(range(1, n + 1))
        for row in genomes:
            if len(row) != n or any(type(x) is not int or x == 0 for x in row):
                raise ValueError("Genomes must be signed permutations of 1,...,n")
            if {abs(x) for x in row} != universe:
                raise ValueError("Every marker must occur once in every genome")
        weights = data.get("weights", [1] * n)
        if len(weights) != n:
            raise ValueError("weights must have one value per marker label")
        # Decimal strings and fraction strings are exact; float JSON scores are
        # converted from their printable decimal representation, never binary.
        weight = tuple(Fraction(str(weights[abs(x) - 1])) for x in genomes[0])
        labels = tuple(abs(x) for x in genomes[0])
        relabel = {lab: i for i, lab in enumerate(labels)}
        refsign = {abs(x): (1 if x > 0 else -1) for x in genomes[0]}
        positions, strands, normalized = [], [], []
        for row in genomes:
            pos = [0] * n
            sign = [0] * n
            newrow = []
            for p, x in enumerate(row):
                i = relabel[abs(x)]
                pos[i] = p
                sign[i] = (1 if x > 0 else -1) * refsign[abs(x)]
                newrow.append(sign[i] * (i + 1))
            positions.append(tuple(pos))
            strands.append(tuple(sign))
            normalized.append(tuple(newrow))
        return cls(tuple(normalized), weight, tuple(positions), tuple(strands), labels)

    def before(self, a: int, b: int) -> bool:
        return a < b and all(
            sign[a] == sign[b] and sign[a] * pos[a] < sign[b] * pos[b]
            for pos, sign in zip(self.position, self.strand)
        )


@dataclass(frozen=True)
class Candidate:
    left: int
    right: int
    chain: tuple[int, ...]
    value: Fraction
    hull: tuple[tuple[int, int], ...]


def endpoint_candidates(model: Model) -> list[Candidate]:
    """Build one maximum-score chain for every feasible endpoint pair.

    Comparability takes O(G n^2) comparisons to precompute.  The n longest-
    path passes take O(n^3) arithmetic/comparison operations, and storing
    all explicit witnesses uses O(n^3) space (predecessors need O(n^2)).
    """
    n = model.n
    edge = [[model.before(a, b) for b in range(n)] for a in range(n)]
    out = []
    for a in range(n):
        value: list[Fraction | None] = [None] * n
        path: list[tuple[int, ...] | None] = [None] * n
        value[a], path[a] = model.weight[a], (a,)
        for b in range(a, n):
            if b > a:
                if not edge[a][b]:
                    continue
                predecessors = [p for p in range(a, b) if value[p] is not None and edge[p][b]]
                p = max(predecessors, key=lambda p: (value[p], -p))
                value[b] = value[p] + model.weight[b]
                path[b] = path[p] + (b,)
            hull = tuple((min(pos[a], pos[b]), max(pos[a], pos[b])) for pos in model.position)
            out.append(Candidate(a, b, path[b], value[b], hull))
    return out


def conflict(a: Candidate, b: Candidate) -> bool:
    return any(max(x[0], y[0]) <= min(x[1], y[1]) for x, y in zip(a.hull, b.hull))


def eligible(candidates: Iterable[Candidate], threshold: Fraction) -> list[Candidate]:
    if threshold < 0:
        raise ValueError("The block threshold must be nonnegative")
    return [c for c in candidates if c.value >= threshold]


def solve(model: Model, threshold: Fraction) -> dict:
    """Exact branch-and-bound on the quadratic endpoint family.

    Each remaining graph is bounded by weighted interval scheduling in each
    individual genome.  This bound is valid under all signs and rational
    scores.  Worst-case running time is exponential, as expected for an
    NP-hard problem; no polynomial exact running time is claimed.
    """
    candidates = eligible(endpoint_candidates(model), threshold)
    m = len(candidates)
    neighbors = [0] * m
    for i in range(m):
        for j in range(i):
            if conflict(candidates[i], candidates[j]):
                neighbors[i] |= 1 << j
                neighbors[j] |= 1 << i
    orders = [sorted(range(m), key=lambda i: candidates[i].hull[g][1])
              for g in range(len(model.genomes))]

    @lru_cache(maxsize=None)
    def upper(mask: int) -> Fraction:
        bounds = []
        for g, order in enumerate(orders):
            items = [i for i in order if mask >> i & 1]
            # Weighted interval scheduling; predecessor lookup by binary search.
            ends: list[int] = []
            dp = [Fraction(0)]
            for i in items:
                left, right = candidates[i].hull[g]
                lo, hi = 0, len(ends)
                while lo < hi:
                    mid = (lo + hi) // 2
                    if ends[mid] < left:
                        lo = mid + 1
                    else:
                        hi = mid
                dp.append(max(dp[-1], dp[lo] + candidates[i].value))
                ends.append(right)
            bounds.append(dp[-1])
        return min(bounds, default=Fraction(0))

    best, best_set, nodes = Fraction(0), (), 0

    def visit(mask: int, value: Fraction, selected: tuple[int, ...]) -> None:
        nonlocal best, best_set, nodes
        nodes += 1
        if value > best:
            best, best_set = value, selected
        if not mask or value + upper(mask) <= best:
            return
        choices = [i for i in range(m) if mask >> i & 1]
        i = max(choices, key=lambda j: ((neighbors[j] & mask).bit_count(), candidates[j].value))
        without = mask & ~(1 << i)
        visit(without & ~neighbors[i], value + candidates[i].value, selected + (i,))
        visit(without, value, selected)

    visit((1 << m) - 1, Fraction(0), ())
    selected = [candidates[i] for i in best_set]
    anchors = sorted({a for c in selected for a in c.chain})
    return {
        "objective": str(best),
        "threshold": str(threshold),
        "anchors": [model.labels[i] for i in anchors],
        "block_cover": [[model.labels[i] for i in c.chain] for c in selected],
        "candidate_count": m,
        "search_nodes": nodes,
        "global_upper_bound": str(best),
        "method": "exact branch-and-bound with per-genome interval bounds",
    }


def write_lp(model: Model, threshold: Fraction, output: Path) -> None:
    """Export an exact binary LP with at most G*n interval clique constraints."""
    candidates = eligible(endpoint_candidates(model), threshold)
    scale = lcm(*(c.value.denominator for c in candidates)) if candidates else 1
    lines = [f"\\ Objective values are scaled by {scale}.", "Maximize"]
    terms = [f"{int(c.value * scale)} x{i}" for i, c in enumerate(candidates)]
    lines.append(" obj: " + (" + ".join(terms) if terms else "0"))
    lines.append("Subject To")
    for g in range(len(model.genomes)):
        for p in range(model.n):
            indices = [i for i, c in enumerate(candidates) if c.hull[g][0] <= p <= c.hull[g][1]]
            if indices:
                lines.append(f" g{g}p{p}: " + " + ".join(f"x{i}" for i in indices) + " <= 1")
    lines.append("Binary")
    lines.extend(f" x{i}" for i in range(len(candidates)))
    lines.append("End")
    output.write_text("\n".join(lines) + "\n")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--threshold", help="Exact rational; defaults to input threshold")
    parser.add_argument("--lp", type=Path, help="Export binary LP instead of solving")
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    model = Model.from_dict(data)
    threshold = Fraction(str(args.threshold if args.threshold is not None else data.get("threshold", 2)))
    if args.lp:
        write_lp(model, threshold, args.lp)
    else:
        print(json.dumps(solve(model, threshold), indent=2))


if __name__ == "__main__":
    main()
