#!/usr/bin/env python3
"""Exact raw-state budgets for two supplied FASTA alignments; standard library only.

These are possible shapes before cost-based pruning, not measured runtimes.
All-gap columns and all-gap rows are handled, with unseen rows sharing a sentinel.
"""
from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path


def read_fasta(path: Path) -> list[str]:
    rows: list[str] = []
    current: list[str] | None = None
    for line in path.read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        if line.startswith(">"):
            if current is not None:
                rows.append("".join(current))
            current = []
        else:
            if current is None:
                raise ValueError(f"{path}: sequence before first FASTA header")
            if any(c.isspace() for c in line):
                raise ValueError(f"{path}: whitespace inside sequence")
            current.append(line)
    if current is not None:
        rows.append("".join(current))
    if not rows:
        raise ValueError(f"{path}: no FASTA rows")
    if len({len(row) for row in rows}) != 1:
        raise ValueError(f"{path}: rows have unequal aligned lengths")
    return rows


def profile(rows: list[str], gap: str = "-") -> dict:
    last = [0] * len(rows)
    occupancy: Counter[int] = Counter()
    history = [0]
    for j, column in enumerate(zip(*rows), 1):
        for i, c in enumerate(column):
            if c != gap:
                if last[i]:
                    occupancy[last[i]] -= 1
                    if occupancy[last[i]] == 0:
                        del occupancy[last[i]]
                last[i] = j
                occupancy[j] += 1
        history.append(len(occupancy))
    longest = 0
    for row in rows:
        run = 0
        for c in row:
            run = run + 1 if c == gap else 0
            longest = max(longest, run)
    return {
        "rows": len(rows), "columns": len(rows[0]),
        "maximum_gap_run": longest,
        "anchor_counts": history,
        "anchor_histogram": dict(sorted(Counter(history).items())),
    }


def delannoy_table(r: int, s: int) -> list[list[int]]:
    d = [[1] * (s + 1) for _ in range(r + 1)]
    for i in range(1, r + 1):
        for j in range(1, s + 1):
            d[i][j] = d[i - 1][j] + d[i][j - 1] + d[i - 1][j - 1]
    return d


def report(a: list[str], b: list[str], gap: str = "-") -> dict:
    pa, pb = profile(a, gap), profile(b, gap)
    ha, hb = pa["anchor_histogram"], pb["anchor_histogram"]
    d = delannoy_table(max(ha), max(hb))
    return {
        "interpretation": "Exact raw ending-shape counts, before cost-based pruning.",
        "left": pa, "right": pb,
        "cells_including_boundaries": (pa["columns"] + 1) * (pb["columns"] + 1),
        "maximum_raw_shapes_per_cell": d[max(ha)][max(hb)],
        "total_raw_shapes": sum(ca * cb * d[r][s]
                                for r, ca in ha.items() for s, cb in hb.items()),
        "sum_squared_raw_shapes": sum(ca * cb * d[r][s] ** 2
                                      for r, ca in ha.items() for s, cb in hb.items()),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("left", type=Path)
    parser.add_argument("right", type=Path)
    parser.add_argument("--gap", default="-", help="single gap character (default: -)")
    args = parser.parse_args()
    if len(args.gap) != 1:
        parser.error("--gap must be one character")
    try:
        result = report(read_fasta(args.left), read_fasta(args.right), args.gap)
    except (OSError, ValueError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
