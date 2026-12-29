#!/usr/bin/env python3
"""Bidirectional bounded-edit ACS with exact source-interval aggregation.

The extension engine is the classical furthest-reaching diagonal algorithm.
This implementation uses a prefix-doubling suffix array and sparse-table RMQ:
O(n log^2 n + A (k+1)^2) time and O(n log n + A + k) working memory.  With a
linear-size, linear-construction constant-query LCE index the corresponding
algorithm uses O(n + A (k+1)^2) time.  The sparse anchor heuristic is not global
exact edit-ACS and no evolutionary-distance calibration is claimed.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path
from typing import Iterable


@dataclass(frozen=True, order=True)
class Anchor:
    source: int
    target: int
    length: int


class LCEIndex:
    """Suffix array, Kasai LCP and sparse RMQ for one integer text."""

    def __init__(self, text: list[int]):
        self.text = text
        n = len(text)
        sa = list(range(n))
        rank = text[:]
        width = 1
        while width < n:
            sa.sort(key=lambda i: (rank[i], rank[i + width] if i + width < n else -10))
            new = [0] * n
            for t in range(1, n):
                i, j = sa[t - 1], sa[t]
                oldkey = (rank[i], rank[i + width] if i + width < n else -10)
                newkey = (rank[j], rank[j + width] if j + width < n else -10)
                new[j] = new[i] + (oldkey != newkey)
            rank = new
            if n == 0 or rank[sa[-1]] == n - 1:
                break
            width *= 2
        self.sa = sa
        self.rank = [0] * n
        for r, i in enumerate(sa):
            self.rank[i] = r
        lcp = [0] * n
        height = 0
        for i in range(n):
            r = self.rank[i]
            if r == 0:
                height = 0
                continue
            j = sa[r - 1]
            while i + height < n and j + height < n and text[i + height] == text[j + height]:
                height += 1
            lcp[r] = height
            height = max(0, height - 1)
        self.rmq = [lcp]
        width = 1
        while 2 * width <= n:
            prev = self.rmq[-1]
            self.rmq.append([min(prev[i], prev[i + width]) for i in range(n - 2 * width + 1)])
            width *= 2
        self.queries = 0

    def lce(self, i: int, j: int) -> int:
        self.queries += 1
        if i == j:
            return len(self.text) - i
        a, b = sorted((self.rank[i], self.rank[j]))
        a += 1
        length = b - a + 1
        level = length.bit_length() - 1
        width = 1 << level
        return min(self.rmq[level][a], self.rmq[level][b - width + 1])


class PairIndex:
    def __init__(self, source: str, target: str):
        self.source, self.target = source, target
        symbols = {c: i + 1 for i, c in enumerate(sorted(set(source + target)))}
        pieces = (source, target, source[::-1], target[::-1])
        offsets, text = [], []
        for i, piece in enumerate(pieces):
            offsets.append(len(text))
            text.extend(symbols[c] for c in piece)
            text.append(-i - 1)
        self.offsets = offsets
        self.index = LCEIndex(text)

    def bounded_lce(self, x: int, y: int, nx: int, ny: int, reverse: bool = False):
        ox, oy = self.offsets[2:4] if reverse else self.offsets[:2]

        def query(i: int, j: int) -> int:
            if i >= nx or j >= ny:
                return 0
            return min(nx - i, ny - j, self.index.lce(ox + x + i, oy + y + j))

        return query

    def longest_anchors(self) -> list[Anchor]:
        """One longest exact match per source suffix; deterministic tie handling.

        Nearest target suffixes on each side in suffix-array order suffice.
        Empty anchors are allowed when no symbol match exists. Target must be
        nonempty; an explicitly supplied anchor can instead use a boundary.
        """
        n, m = len(self.source), len(self.target)
        if not m:
            return [Anchor(i, 0, 0) for i in range(n)]
        oy = self.offsets[1]
        candidate: list[tuple[int, int] | None] = [None] * n
        for order in (self.index.sa, reversed(self.index.sa)):
            nearest = None
            for position in order:
                if oy <= position < oy + m:
                    nearest = position - oy
                elif 0 <= position < n and nearest is not None:
                    length = min(n - position, m - nearest,
                                 self.index.lce(position, oy + nearest))
                    value = (length, -nearest)
                    if candidate[position] is None or value > candidate[position]:
                        candidate[position] = value
        return [Anchor(i, -value[1], value[0]) for i, value in enumerate(candidate)]


def extension_reaches(nx: int, ny: int, budget: int, lce, *, keep_fronts: bool = False):
    """Maximum consumed source lengths for all edit budgets <= budget.

    Each frontier entry is the furthest source coordinate at diagonal x-y.
    Boundary clipping is essential: a frontier at the end of a string can be
    clipped backward on its diagonal before taking the next edit. Classical
    diagonal monotonicity makes that predecessor reachable at the same budget.
    """
    if min(nx, ny, budget) < 0:
        raise ValueError("Lengths and budget must be nonnegative")
    previous = {0: lce(0, 0)}
    reaches = [previous[0]]
    fronts = [previous.copy()] if keep_fronts else None
    for e in range(1, budget + 1):
        if not keep_fronts and reaches[-1] == nx:
            reaches.extend([nx] * (budget + 1 - len(reaches)))
            break
        current = {}
        for diagonal in range(max(-e, -ny), min(e, nx) + 1):
            best = previous.get(diagonal, -1)
            for dx, dy in ((1, 1), (1, 0), (0, 1)):
                old_diagonal = diagonal - dx + dy
                if old_diagonal not in previous:
                    continue
                predecessor = min(previous[old_diagonal], nx - dx,
                                  ny - dy + old_diagonal)
                if predecessor >= max(0, old_diagonal):
                    best = max(best, predecessor + dx)
            if best >= max(0, diagonal):
                current[diagonal] = best + lce(best, best - diagonal)
        previous = current
        reaches.append(max(current.values(), default=0))
        if keep_fronts:
            fronts.append(current.copy())
    return (reaches, fronts) if keep_fronts else reaches


def anchor_intervals(pair: PairIndex, anchor: Anchor, budget: int) -> list[tuple[int, int]]:
    x, y, h = anchor.source, anchor.target, anchor.length
    n, m = len(pair.source), len(pair.target)
    if not (0 <= x <= x + h <= n and 0 <= y <= y + h <= m):
        raise ValueError("Anchor endpoints are out of range")
    if pair.source[x:x + h] != pair.target[y:y + h]:
        raise ValueError("Anchor does not describe an exact match")
    left = extension_reaches(x, y, budget,
                             pair.bounded_lce(n - x, m - y, x, y, reverse=True))
    right = extension_reaches(n - x - h, m - y - h, budget,
                              pair.bounded_lce(x + h, y + h, n - x - h, m - y - h))
    return [(x - left[e], x + h + right[budget - e]) for e in range(budget + 1)]


def interval_profile(length: int, intervals: Iterable[tuple[int, int]]) -> list[int]:
    """Maximum right endpoint among intervals that have begun, minus position."""
    endpoint = [0] * (length + 1)
    for left, right in intervals:
        if not 0 <= left <= right <= length:
            raise ValueError("Invalid source interval")
        endpoint[left] = max(endpoint[left], right)
    furthest = 0
    profile = []
    for i in range(length):
        furthest = max(furthest, endpoint[i])
        profile.append(max(0, furthest - i))
    return profile


def indel_profile(source: str, target: str, budget: int,
                  anchors: Iterable[Anchor] | None = None) -> dict:
    if budget < 0:
        raise ValueError("Edit budget must be nonnegative")
    pair = PairIndex(source, target)
    chosen = list(pair.longest_anchors() if anchors is None else anchors)
    # Stream each anchor's k+1 intervals into the source endpoint array.
    profile = interval_profile(len(source),
        (interval for anchor in chosen for interval in anchor_intervals(pair, anchor, budget)))
    average = Fraction(sum(profile), len(profile)) if profile else Fraction(0)
    return {"profile": profile, "acs": str(average), "acs_float": float(average),
            "anchors": len(chosen), "budget": budget,
            "lce_queries": pair.index.queries,
            "source_length": len(source), "target_length": len(target)}


def read_fasta(path: str) -> list[tuple[str, str]]:
    records, name, parts = [], None, []
    for raw in Path(path).read_text().splitlines():
        line = raw.strip()
        if not line:
            continue
        if line.startswith(">"):
            if name is not None:
                records.append((name, "".join(parts)))
            name, parts = line[1:].strip(), []
        elif name is None:
            raise ValueError("FASTA sequence before its first header")
        else:
            parts.append(line)
    if name is not None:
        records.append((name, "".join(parts)))
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fasta", nargs="?", help="FASTA containing exactly two sequences")
    parser.add_argument("--x", help="Literal source sequence")
    parser.add_argument("--y", help="Literal target sequence")
    parser.add_argument("--k", type=int, default=2, help="Unit edit budget")
    parser.add_argument("--output", help="JSON output path (otherwise stdout)")
    args = parser.parse_args()
    if args.fasta:
        records = read_fasta(args.fasta)
        if len(records) != 2:
            parser.error("The FASTA input must contain exactly two sequences")
        (nx, x), (ny, y) = records
    elif args.x is not None and args.y is not None:
        nx, ny, x, y = "source", "target", args.x, args.y
    else:
        parser.error("Supply a two-record FASTA or both --x and --y")
    if args.k < 0:
        parser.error("--k must be nonnegative")
    result = {"source": nx, "target": ny,
              "forward": indel_profile(x, y, args.k),
              "reverse": indel_profile(y, x, args.k),
              "scope": "Exact source-subinterval closure for selected anchors; heuristic for global edit-ACS"}
    output = json.dumps(result, indent=2) + "\n"
    if args.output:
        Path(args.output).write_text(output)
    else:
        print(output, end="")


if __name__ == "__main__":
    main()
