#!/usr/bin/env python3
"""Exact one-run UPGMA guide uniqueness certificate; standard-library only.

Arithmetic uses Fraction throughout. A binary guide is its unordered clade set.
The detector does not predict whether different guides yield different MSAs.
"""
from __future__ import annotations
import argparse
from fractions import Fraction
import heapq
import json
from typing import Iterable


def read_matrix(raw: list[list[int | str]]) -> list[list[Fraction]]:
    n = len(raw)
    if not n or any(len(row) != n for row in raw):
        raise ValueError("a nonempty square matrix is required")
    if any(isinstance(x, (float, bool)) for row in raw for x in row):
        raise ValueError("use integers or exact rational strings, never floats")
    d = [[Fraction(x) for x in row] for row in raw]
    if any(d[i][j] != d[j][i] for i in range(n) for j in range(n)):
        raise ValueError("the matrix must be symmetric")
    if any(d[i][i] != 0 for i in range(n)):
        raise ValueError("diagonal entries must be zero")
    if any(x < 0 for row in d for x in row):
        raise ValueError("dissimilarities must be nonnegative")
    return d


def _key(a: int, b: int) -> tuple[int, int]:
    return (a, b) if a < b else (b, a)


def _run(d: list[list[Fraction]], forced: Iterable[tuple[tuple[int, ...], tuple[int, ...]]] = ()):
    n = len(d)
    active = set(range(n))
    blocks = {i: (i,) for i in active}
    weights = {i: 1 for i in active}
    distances = {(i, j): d[i][j] for i in active for j in active if i < j}
    heap = [(v, i, j) for (i, j), v in distances.items()]
    heapq.heapify(heap)
    events = []
    first_collision = None
    forced = list(forced)
    while len(active) > 1:
        while True:
            m, a, b = heapq.heappop(heap)
            if a in active and b in active:
                break
        popped = (m, a, b)
        if len(events) < len(forced):
            wanted_a, wanted_b = forced[len(events)]
            inverse = {v: k for k, v in blocks.items() if k in active}
            a, b = inverse[wanted_a], inverse[wanted_b]
            if distances[_key(a, b)] != m:
                raise ValueError("forced merge is not globally minimal")
            if _key(a, b) != popped[1:]:
                heapq.heappush(heap, popped)
        collision = None
        for c in sorted(active - {a, b}):
            if distances[_key(a, c)] == m:
                collision = (a, c)
                break
            if distances[_key(b, c)] == m:
                collision = (b, c)
                break
        if collision is not None and first_collision is None:
            x, y = collision
            first_collision = {
                "step": len(events),
                "reference_pair": [list(blocks[a]), list(blocks[b])],
                "alternative_pair": [list(blocks[x]), list(blocks[y])],
                "distance": str(m),
            }
        events.append({"left": list(blocks[a]), "right": list(blocks[b]),
                       "distance": str(m), "isolated": collision is None})
        cnew = n + len(events) - 1
        remaining = active - {a, b}
        blocks[cnew] = tuple(sorted(blocks[a] + blocks[b]))
        weights[cnew] = weights[a] + weights[b]
        for c in remaining:
            v = (weights[a] * distances[_key(a, c)] +
                 weights[b] * distances[_key(b, c)]) / weights[cnew]
            distances[_key(cnew, c)] = v
            heapq.heappush(heap, (v, *_key(cnew, c)))
        active = remaining | {cnew}
    return events, first_collision


def output_clades(events):
    return sorted([sorted(e["left"] + e["right"]) for e in events], key=lambda x: (len(x), x))


def certify(raw):
    d = read_matrix(raw)
    trace, collision = _run(d)
    result = {"unique_binary_guide": collision is None, "trace": trace,
              "clades": output_clades(trace)}
    if collision is not None:
        prefix = [(tuple(e["left"]), tuple(e["right"])) for e in trace[:collision["step"]]]
        prefix.append(tuple(tuple(c) for c in collision["alternative_pair"]))
        other, _ = _run(d, prefix)
        result["collision"] = collision
        result["alternative_trace"] = other
        result["alternative_clades"] = output_clades(other)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON file with matrix key")
    args = parser.parse_args()
    with open(args.input, encoding="utf-8") as f:
        data = json.load(f)
    print(json.dumps(certify(data["matrix"]), indent=2))


if __name__ == "__main__":
    main()
