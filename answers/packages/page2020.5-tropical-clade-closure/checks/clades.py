#!/usr/bin/env python3
"""Exact clade queries for finite max-plus hulls of ultrametrics.

Arithmetic uses fractions.Fraction. Diagonals are ignored and emitted as zero.
The closure enumeration is Ganter's classical NextClosure algorithm.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
from typing import Iterable, Iterator, Sequence

Matrix = tuple[tuple[Fraction, ...], ...]
Sample = tuple[Matrix, ...]


def matrix(values: Sequence[Sequence[object]]) -> Matrix:
    return tuple(tuple(Fraction(x) for x in row) for row in values)


def validate(sample: Sequence[Matrix]) -> int:
    if not sample:
        raise ValueError("At least one input tree is required.")
    n = len(sample[0])
    if n == 0:
        raise ValueError("At least one taxon is required.")
    for j, u in enumerate(sample):
        if len(u) != n or any(len(row) != n for row in u):
            raise ValueError("Every matrix must have the same square shape.")
        for a, b in combinations(range(n), 2):
            if u[a][b] != u[b][a]:
                raise ValueError(f"Input {j} is not symmetric at {(a, b)}.")
        for a, b, c in combinations(range(n), 3):
            distances = sorted((u[a][b], u[a][c], u[b][c]))
            if distances[1] != distances[2]:
                raise ValueError(f"Input {j} is not ultrametric at {(a, b, c)}.")
    return n


def height(u: Matrix, C: Iterable[int]) -> Fraction:
    pairs = list(combinations(sorted(C), 2))
    if not pairs:
        raise ValueError("An internal height requires at least two taxa.")
    return max(u[a][b] for a, b in pairs)


def tropical(sample: Sequence[Matrix], weights: Sequence[Fraction]) -> Matrix:
    if len(weights) != len(sample):
        raise ValueError("There must be one weight per input tree.")
    n = len(sample[0])
    return tuple(tuple(Fraction(0) if a == b else
                       max(weights[j] + u[a][b] for j, u in enumerate(sample))
                       for b in range(n)) for a in range(n))


def is_clade(u: Matrix, C: Iterable[int]) -> bool:
    C = frozenset(C)
    outside = set(range(len(u))) - C
    if len(C) < 2 or not outside:
        return True
    return height(u, C) < min(u[a][b] for a in C for b in outside)


def separation(u: Matrix, C: Iterable[int]) -> Fraction:
    C = frozenset(C)
    outside = set(range(len(u))) - C
    if len(C) < 2 or not outside:
        raise ValueError("A separation margin requires a proper nontrivial clade.")
    return min(u[a][b] for a in C for b in outside) - height(u, C)


def closure(sample: Sequence[Matrix], C: Iterable[int]) -> frozenset[int]:
    C = frozenset(C)
    if len(C) < 2:
        return C
    anchor = min(C)
    heights = [height(u, C) for u in sample]
    return C | frozenset(y for y in range(len(sample[0])) if y not in C and
                         all(u[anchor][y] <= h for u, h in zip(sample, heights)))


def clade_query(sample: Sequence[Matrix], C: Iterable[int]) -> dict:
    n = validate(sample)
    C = frozenset(C)
    if not C <= set(range(n)):
        raise ValueError("A candidate taxon is outside the sample.")
    if len(C) < 2 or len(C) == n:
        weights = tuple(Fraction(0) for _ in sample)
        return {"clade": sorted(C), "realizable": True, "closure": sorted(C),
                "margin": None, "weights": weights, "witness": tropical(sample, weights),
                "obstruction": None, "boundary": "trivial clade"}
    heights = tuple(height(u, C) for u in sample)
    weights = tuple(-h for h in heights)
    z = tropical(sample, weights)
    delta = separation(z, C)
    closed = closure(sample, C)
    obstruction = None
    if closed != C:
        outsider = min(closed - C)
        anchor = min(C)
        obstruction = {"anchor": anchor, "outsider": outsider,
                       "bounds": [{"input": j, "distance": u[anchor][outsider], "height": h}
                                  for j, (u, h) in enumerate(zip(sample, heights))]}
    return {"clade": sorted(C), "realizable": delta > 0, "closure": sorted(closed),
            "margin": delta, "weights": weights, "witness": z,
            "obstruction": obstruction, "boundary": None}


def closed_sets(sample: Sequence[Matrix]) -> Iterator[frozenset[int]]:
    """Ganter's NextClosure, including the empty set, singletons, and full set."""
    n = len(sample[0])
    A = closure(sample, ())
    while True:
        yield A
        for i in reversed(range(n)):
            if i in A:
                continue
            prefix = frozenset(x for x in A if x < i)
            B = closure(sample, prefix | {i})
            if frozenset(x for x in B if x < i) == prefix:
                A = B
                break
        else:
            return


def encode(value):
    if isinstance(value, Fraction):
        return str(value)
    if isinstance(value, (tuple, list, frozenset, set)):
        return [encode(x) for x in value]
    if isinstance(value, dict):
        return {str(k): encode(v) for k, v in value.items()}
    return value


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON with matrices and optional clade (zero-based labels).")
    parser.add_argument("--enumerate", action="store_true", help="Enumerate all closed subsets.")
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    sample = tuple(matrix(u) for u in data["matrices"])
    n = validate(sample)
    if args.enumerate:
        result = [{"clade": sorted(C), "nontrivial": 2 <= len(C) < n}
                  for C in closed_sets(sample)]
    else:
        result = clade_query(sample, data["clade"])
    print(json.dumps(encode(result), indent=2))


if __name__ == "__main__":
    main()
