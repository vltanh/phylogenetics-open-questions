#!/usr/bin/env python3
"""Exact sparse WITCH-NG consensus, including the upstream dense tie policy.

Coordinates are zero based.  Input weights are the already-aggregated rewards,
not HMM probabilities: upstream contributes p_h * nongap_count(h, column).
The exact interface uses fractions.Fraction; --float is an experimental replay
mode for finite binary64 weights.  No HMM fitting/search step is implemented.
"""
from __future__ import annotations

import argparse
import json
import math
import sys
from dataclasses import dataclass
from fractions import Fraction
from typing import Union

Number = Union[Fraction, float, int]


@dataclass(frozen=True)
class Endpoint:
    row: int
    col: int
    value: Number
    parent: int


@dataclass
class Result:
    score: Number
    mapping: list[int]
    endpoints: list[Endpoint]
    winner: int
    query_nodes: int
    update_nodes: int
    compressed_columns: int


def solve_matching_problem(shape: tuple[int, int],
                           weights: dict[tuple[int, int], Number]) -> Result:
    """Return an optimum and the same tie choice as the rational dense DP.

    The compressed axes include every supplied key, even a key of weight <= 0,
    matching upstream compress_coordinates.  Only positive cells may be matched.
    Empty input, empty dimensions, nonpositive weights, and duplicate rewards
    aggregated by the caller are supported.  NaN/Inf are rejected.

    If r is the number of keys and b the number of distinct column coordinates,
    this dictionary interface costs O(r log r + r log(b+1) + shape[0]) arithmetic
    operations and O(r+b+shape[0]) memory.  Rational bit costs are additional.
    """
    n, m = shape
    if n < 0 or m < 0:
        raise ValueError("negative shape")
    for (i, j), w in weights.items():
        if not (0 <= i < n and 0 <= j < m):
            raise ValueError("cell outside shape")
        if isinstance(w, float) and not math.isfinite(w):
            raise ValueError("weights must be finite")
    columns = sorted({j for _, j in weights})
    rank = {j: t + 1 for t, j in enumerate(columns)}
    b = len(columns)
    tree = [-1] * (b + 1)
    exact = [-1] * (b + 1)
    endpoints: list[Endpoint] = []
    query_nodes = update_nodes = 0

    def score(k: int) -> Number:
        return 0 if k < 0 else endpoints[k].value

    def general_better(a: int, c: int) -> int:
        # A prefix maximum; ties: least row, then greatest column.
        if a < 0:
            return c
        if c < 0:
            return a
        x, y = endpoints[a], endpoints[c]
        return a if (x.value, -x.row, x.col) >= (y.value, -y.row, y.col) else c

    def column_better(a: int, c: int) -> int:
        # Same column; ties: greatest row.
        if a < 0:
            return c
        if c < 0:
            return a
        x, y = endpoints[a], endpoints[c]
        return a if (x.value, x.row) >= (y.value, y.row) else c

    def prefix(t: int) -> int:
        nonlocal query_nodes
        winner = -1
        u = t
        while u:
            query_nodes += 1
            winner = general_better(winner, tree[u])
            u -= u & -u
        # A maximizing endpoint on the rectangle's boundary column wins over
        # every interior endpoint.  If absent, use the general prefix order.
        if t and exact[t] >= 0 and score(exact[t]) == score(winner):
            return exact[t]
        return winner

    def insert(t: int, k: int) -> None:
        nonlocal update_nodes
        exact[t] = column_better(exact[t], k)
        while t <= b:
            update_nodes += 1
            tree[t] = general_better(tree[t], k)
            t += t & -t

    # Whole rows are queried before any update: one query residue cannot match
    # two backbone columns.  Sorting is over sparse keys only.
    items = sorted(weights.items())
    at = 0
    while at < len(items):
        stop = at + 1
        row = items[at][0][0]
        while stop < len(items) and items[stop][0][0] == row:
            stop += 1
        pending: list[tuple[int, int]] = []
        for (_, col), w in items[at:stop]:
            if w <= 0:
                continue
            t = rank[col]
            parent = prefix(t - 1)
            value = score(parent) + w
            if isinstance(value, float) and not math.isfinite(value):
                raise ValueError("score overflow")
            k = len(endpoints)
            endpoints.append(Endpoint(row, col, value, parent))
            pending.append((t, k))
        for t, k in pending:
            insert(t, k)
        at = stop

    winner = prefix(b)
    mapping = [-1] * n
    current = winner
    while current >= 0:
        p = endpoints[current]
        mapping[p.row] = p.col
        current = p.parent
    return Result(score(winner), mapping, endpoints, winner,
                  query_nodes, update_nodes, b)


def score_from_hmm_alignments(
    alignments: list[list[tuple[int, int, int]]],
    probabilities: list[Number],
) -> dict[tuple[int, int], Number]:
    """Aggregate (query, backbone, nongap_count) from monotone HMM alignments.

    The probabilities need not be renormalized on this selected subset.
    """
    if len(alignments) != len(probabilities):
        raise ValueError("one probability per HMM alignment is required")
    weights: dict[tuple[int, int], Number] = {}
    for alignment, p in zip(alignments, probabilities):
        if p < 0 or (isinstance(p, float) and not math.isfinite(p)):
            raise ValueError("probabilities must be finite and nonnegative")
        previous = (-1, -1)
        for i, j, count in alignment:
            if not (i > previous[0] and j > previous[1] and count > 0):
                raise ValueError("HMM matches must strictly increase; counts must be positive")
            previous = (i, j)
            weights[i, j] = weights.get((i, j), 0) + p * count
    return weights


def pairwise_extension(query: str, backbone_columns: int,
                       mapping: list[int]) -> tuple[str, list[int | None]]:
    """Render one query against backbone-column placeholders.

    Returns (query_row, column_map).  A None column is a singleton insertion;
    insertions use lower case, matched residues upper case, absent residues '-'.
    The original backbone columns occur exactly once and in original order.
    This helper does not claim identical multi-query insertion layout upstream.
    """
    if len(query) != len(mapping):
        raise ValueError("query length differs from map")
    used = [j for j in mapping if j >= 0]
    if any(a >= b for a, b in zip(used, used[1:])) or any(j >= backbone_columns for j in used):
        raise ValueError("mapping is not a strict partial matching")
    row: list[str] = []
    colmap: list[int | None] = []
    next_col = 0
    for letter, j in zip(query, mapping):
        if j < 0:
            row.append(letter.lower())
            colmap.append(None)
            continue
        while next_col < j:
            row.append("-")
            colmap.append(next_col)
            next_col += 1
        row.append(letter.upper())
        colmap.append(j)
        next_col = j + 1
    while next_col < backbone_columns:
        row.append("-")
        colmap.append(next_col)
        next_col += 1
    return "".join(row), colmap


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", help="JSON file; otherwise standard input")
    parser.add_argument("--float", action="store_true", help="experimental finite binary64 replay")
    parser.add_argument("--certificate", action="store_true", help="include endpoint Bellman labels")
    args = parser.parse_args()
    data = json.load(open(args.input) if args.input else sys.stdin)
    parse = float if args.float else Fraction
    weights: dict[tuple[int, int], Number] = {}
    for i, j, value in data["weights"]:
        weights[i, j] = weights.get((i, j), 0) + parse(value)
    result = solve_matching_problem((data["query_length"], data["backbone_columns"]), weights)
    output = {"score": str(result.score), "mapping": result.mapping,
              "positive_cells": len(result.endpoints),
              "compressed_columns": result.compressed_columns,
              "fenwick_nodes_visited": result.query_nodes + result.update_nodes,
              "arithmetic": "binary64-experimental" if args.float else "exact-rational"}
    if args.certificate:
        output["endpoints"] = [dict(row=p.row, col=p.col, value=str(p.value), parent=p.parent)
                               for p in result.endpoints]
        output["winner"] = result.winner
    json.dump(output, sys.stdout, indent=2)
    print()


if __name__ == "__main__":
    main()
