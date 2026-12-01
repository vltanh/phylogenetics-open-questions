#!/usr/bin/env python3
"""Exact rational overlap-aware phylo-k-mer anchor chaining.

The fast routine takes a fixed positive k, a finite set of (query, reference)
starts, and a rational gain for every mapped pair.  It returns every DP value,
predecessors, the best chain and its literal union of sites.  No query/reference
alignment matrix is needed.  Probabilities can be used to construct anchors;
log-likelihood gains, if approximated by rationals, are exact *for those supplied
gains*.  No statistical or floating-point accuracy claim is made.
"""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from bisect import bisect_right
import heapq
import json
import sys
from typing import Callable, Iterable


@dataclass(frozen=True, order=True)
class Anchor:
    q: int
    r: int


@dataclass
class Result:
    k: int
    anchors: list[Anchor]
    values: list[Fraction]
    predecessors: list[int | None]
    chain: list[Anchor]
    score: Fraction
    sites: set[tuple[int, int]]


def follows(k: int, a: Anchor, b: Anchor) -> bool:
    return a.q < b.q and a.r < b.r and (
        (a.q + k <= b.q and a.r + k <= b.r)
        or b.q + a.r == a.q + b.r
    )


def anchor_sites(k: int, a: Anchor) -> set[tuple[int, int]]:
    return {(a.q + t, a.r + t) for t in range(k)}


class _PrefixMaximum:
    def __init__(self, n: int):
        self.tree: list[tuple[Fraction, int] | None] = [None] * (n + 1)

    def update(self, i: int, value: Fraction, anchor: int) -> None:
        candidate = (value, -anchor)
        while i < len(self.tree):
            if self.tree[i] is None or candidate > self.tree[i]:
                self.tree[i] = candidate
            i += i & -i

    def query(self, i: int) -> tuple[Fraction, int] | None:
        best = None
        while i:
            if self.tree[i] is not None and (best is None or self.tree[i] > best):
                best = self.tree[i]
            i -= i & -i
        return None if best is None else (best[0], -best[1])


def solve(k: int, anchors: Iterable[Anchor], gain: Callable[[int, int], Fraction]) -> Result:
    """O(H log H + H k) exact arithmetic operations, O(H) state plus output.

    The O(H k) gain calls can be reduced to the total union lengths of the
    anchor intervals on their diagonals.  Integer/rational bit costs depend
    on the inputs and are not included in the arithmetic operation count.
    """
    if type(k) is not int or k < 1:
        raise ValueError("k must be positive")
    aa = sorted(set(anchors))
    if any(type(a.q) is not int or type(a.r) is not int or a.q < 0 or a.r < 0 for a in aa):
        raise ValueError("anchor coordinates must be nonnegative")
    h = len(aa)
    if not aa:
        return Result(k, [], [], [], [], Fraction(0), set())

    # Integrate only the union of intervals on each diagonal.  A gap adds zero
    # to the potential; no overlap transition can cross such a gap.  Store
    # values at the O(H) endpoints, not at all O(H k) individual sites.
    diagonal: dict[int, list[int]] = defaultdict(list)
    for i, a in enumerate(aa):
        diagonal[a.q - a.r].append(i)
    ends = [Fraction(0)] * h
    full = [Fraction(0)] * h
    for d, indices in diagonal.items():
        events: dict[int, tuple[list[int], list[int]]] = {}
        starts: dict[int, Fraction] = {}
        for i in indices:
            events.setdefault(aa[i].q, ([], []))[0].append(i)
            events.setdefault(aa[i].q + k, ([], []))[1].append(i)
        cursor, potential, active = min(events), Fraction(0), 0
        for position in sorted(events):
            if active:
                for q in range(cursor, position):
                    potential += Fraction(gain(q, q - d))
            cursor = position
            starting, ending = events[position]
            for i in ending:
                ends[i] = potential
                full[i] = potential - starts[i]
            for i in starting:
                starts[i] = potential
            active += len(starting) - len(ending)

    coordinates = sorted({a.r + k for a in aa})
    coordinate_index = {r: i + 1 for i, r in enumerate(coordinates)}
    fenwick = _PrefixMaximum(len(coordinates))
    pending: list[tuple[int, int]] = []
    overlap: dict[int, list[tuple[Fraction, int, int]]] = defaultdict(list)
    values = [Fraction(0)] * h
    predecessors: list[int | None] = [None] * h

    for i, a in enumerate(aa):
        while pending and pending[0][0] <= a.q:
            _, j = heapq.heappop(pending)
            fenwick.update(coordinate_index[aa[j].r + k], values[j], j)
        best, predecessor = full[i], None
        disjoint = fenwick.query(bisect_right(coordinates, a.r))
        if disjoint is not None and disjoint[0] + full[i] > best:
            best, predecessor = disjoint[0] + full[i], disjoint[1]

        d = a.q - a.r
        candidates = overlap[d]
        while candidates and candidates[0][2] <= a.q:
            heapq.heappop(candidates)
        if candidates:
            neg_value, j, _ = candidates[0]
            candidate = ends[i] - neg_value
            if candidate > best:
                best, predecessor = candidate, j
        values[i], predecessors[i] = best, predecessor
        heapq.heappush(pending, (a.q + k, i))
        heapq.heappush(candidates, (ends[i] - best, i, a.q + k))

    score = max(Fraction(0), max(values))
    path: list[Anchor] = []
    if score > 0:
        winner: int | None = values.index(score)
        while winner is not None:
            path.append(aa[winner])
            winner = predecessors[winner]
        path.reverse()
    sites: set[tuple[int, int]] = set()
    for a in path:
        sites.update(anchor_sites(k, a))
    return Result(k, aa, values, predecessors, path, score, sites)


def verify_certificate(result: Result, gain: Callable[[int, int], Fraction]) -> None:
    """Independent quadratic certificate checker using literal set differences.

    Checks every predecessor inequality and one attaining path per state.
    This checker does not reuse the sweep, potentials or range-max code.
    """
    k, aa, values, pred = result.k, result.anchors, result.values, result.predecessors
    if type(k) is not int or k < 1:
        raise AssertionError("invalid k")
    if any(type(a.q) is not int or type(a.r) is not int or a.q < 0 or a.r < 0 for a in aa):
        raise AssertionError("invalid anchor coordinates")
    if aa != sorted(set(aa)):
        raise AssertionError("anchors must be sorted and unique")
    if len(values) != len(aa) or len(pred) != len(aa):
        raise AssertionError("certificate length mismatch")
    if type(result.score) is not Fraction or any(type(v) is not Fraction for v in values):
        raise AssertionError("certificate scores must be exact Fractions")
    if any(j is not None and type(j) is not int for j in pred):
        raise AssertionError("predecessor indices must be integers")
    traces: list[list[Anchor]] = []
    for i, a in enumerate(aa):
        sites = anchor_sites(k, a)
        base = sum((Fraction(gain(q, r)) for q, r in sites), Fraction(0))
        if values[i] < base:
            raise AssertionError("singleton upper bound fails")
        for j, b in enumerate(aa):
            if follows(k, b, a):
                new = sites - anchor_sites(k, b)
                increment = sum((Fraction(gain(q, r)) for q, r in new), Fraction(0))
                if values[i] < values[j] + increment:
                    raise AssertionError("predecessor upper bound fails")
        if pred[i] is None:
            trace = [a]
        else:
            j = pred[i]
            if not 0 <= j < i or not follows(k, aa[j], a):
                raise AssertionError("invalid predecessor witness")
            trace = traces[j] + [a]
        union: set[tuple[int, int]] = set()
        for b in trace:
            union.update(anchor_sites(k, b))
        attained = sum((Fraction(gain(q, r)) for q, r in union), Fraction(0))
        if attained != values[i]:
            raise AssertionError("attainment witness fails")
        traces.append(trace)
    expected = max([Fraction(0)] + values)
    if result.score != expected:
        raise AssertionError("global optimum mismatch")
    if any(not follows(k, a, b) for a, b in zip(result.chain, result.chain[1:])):
        raise AssertionError("returned chain is not collinear")
    union: set[tuple[int, int]] = set()
    for a in result.chain:
        union.update(anchor_sites(k, a))
    if any(a not in aa for a in result.chain) or union != result.sites:
        raise AssertionError("returned chain/site mismatch")
    if sum((Fraction(gain(q, r)) for q, r in union), Fraction(0)) != result.score:
        raise AssertionError("returned chain does not attain the optimum")


def profile_anchors(query: str, profile: list[dict[str, Fraction]], k: int,
                    threshold: Fraction) -> list[Anchor]:
    """Transparent reference adapter: retain each position with product > threshold.

    This enumerates (query start, reference start) and is not an efficient IPK
    replacement.  A position-retaining phylo-k-mer index can supply the identical
    anchor list by lookups.  One call is for one fixed ghost-node profile.
    """
    if k < 1 or threshold < 0:
        raise ValueError("positive k and nonnegative threshold required")
    if any(any(p < 0 for p in row.values()) or sum(row.values()) != 1 for row in profile):
        raise ValueError("every profile row must be a probability distribution")
    answer = []
    for i in range(len(query) - k + 1):
        for j in range(len(profile) - k + 1):
            probability = Fraction(1)
            for t in range(k):
                probability *= profile[j + t].get(query[i + t], Fraction(0))
            if probability > threshold:
                answer.append(Anchor(i, j))
    return answer


def main() -> None:
    raw = json.load(sys.stdin)
    gains = [[Fraction(str(x)) for x in row] for row in raw["gains"]]
    aa = [Anchor(*pair) for pair in raw["anchors"]]
    k = int(raw["k"])
    if any(a.q + k > len(gains) or any(a.r + k > len(row) for row in gains[a.q:a.q + k])
           for a in aa):
        raise ValueError("gain matrix does not cover every anchor")
    gain = lambda q, r: gains[q][r]
    result = solve(k, aa, gain)
    verify_certificate(result, gain)
    json.dump({"score": str(result.score), "chain": [[a.q, a.r] for a in result.chain],
               "sites": sorted(result.sites), "anchors": [[a.q, a.r] for a in result.anchors],
               "values": list(map(str, result.values)), "predecessors": result.predecessors,
               "certificate_checked": True}, sys.stdout, indent=2)
    print()


if __name__ == "__main__":
    main()
