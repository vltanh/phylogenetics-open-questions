#!/usr/bin/env python3
"""Robust TOM reconstruction by pair completion, with exact rational arithmetic.

Input JSON: {"labels": [...], "root": label, "epsilon": "1/7",
             "distances": [["0", ...], ...]}.
The correctness promise is a TOM source network with its required base observed,
uniform distance error at most epsilon, and every positive origin > 6 epsilon.
The algorithm does not need to know the minimum positive origin.

Running without --input is deliberately unsupported; use checks/verify.py for
independent, source-graph-generated regression tests. This Python implementation
is checked experimentally; the mathematical reconstruction rules are verified
in the accompanying Lean development.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path
from typing import Hashable, Sequence


@dataclass
class Reconstruction:
    representatives: list[tuple[int, int]]
    candidate_classes: dict[tuple[int, int], int]
    ancestors: list[list[bool]]
    edges: set[tuple[int, int]]
    heights: list[Fraction]
    origins: list[Fraction]
    raw_origins: list[Fraction]
    observed_vertices: list[int]


def reconstruct(distances: Sequence[Sequence[Fraction]], root: int,
                epsilon: Fraction) -> Reconstruction:
    """Recover the weighted graph under the documented noise promise.

    Arithmetic-operation complexity is O(n^4), where n is the number of
    observations. Fraction bit complexity is additional. Labels are retained
    by observed_vertices; internal class numbers have no biological meaning.
    """
    n = len(distances)
    if not n or not 0 <= root < n or epsilon < 0:
        raise ValueError("Nonempty observations, valid root, and epsilon >= 0 required")
    if any(len(row) != n for row in distances):
        raise ValueError("Distances must form an n by n matrix")
    d = [[Fraction(x) for x in row] for row in distances]
    eta = 3 * epsilon / 2
    g = [[(d[root][i] + d[root][j] - d[i][j]) / 2
          for j in range(n)] for i in range(n)]

    def common(p: tuple[int, int], q: tuple[int, int]) -> Fraction:
        a, b = p
        c, e = q
        return min(g[a][b], g[a][c], g[a][e],
                   g[b][c], g[b][e], g[c][e])

    def same(p: tuple[int, int], q: tuple[int, int]) -> bool:
        hp, hq = g[p[0]][p[1]], g[q[0]][q[1]]
        return abs(hp - hq) <= 2 * eta and hp + hq - 2 * common(p, q) <= 4 * eta

    reps: list[tuple[int, int]] = []
    classes: dict[tuple[int, int], int] = {}
    for a in range(n):
        for b in range(n):
            p = (a, b)
            k = next((k for k, q in enumerate(reps) if same(p, q)), None)
            if k is None:
                k = len(reps)
                reps.append(p)
            classes[p] = k
    count = len(reps)
    heights = [g[a][b] for a, b in reps]
    ancestor = [[2 * (heights[i] - common(p, q)) <= 4 * eta
                 for q in reps] for i, p in enumerate(reps)]
    # Under the promise this order sorts all comparable vertices correctly.
    decreasing = sorted(range(count), key=lambda i: heights[i], reverse=True)
    edges: set[tuple[int, int]] = set()
    raw = [Fraction(0) for _ in reps]
    for v in range(count):
        parents: list[int] = []
        for u in decreasing:
            if u != v and ancestor[u][v] and not any(ancestor[u][p] for p in parents):
                parents.append(u)
                if len(parents) > 2:
                    raise ValueError("Recovered vertex has more than two parents: promise violated")
        edges.update((p, v) for p in parents)
        if not parents:
            raw[v] = Fraction(0)
        elif len(parents) == 1:
            raw[v] = heights[v] - heights[parents[0]]
        else:
            p, q = parents
            common_ancestors = [u for u in range(count) if ancestor[u][p] and ancestor[u][q]]
            if not common_ancestors:
                raise ValueError("Recovered parents have no common ancestor: promise violated")
            m = max(common_ancestors, key=lambda u: heights[u])
            raw[v] = heights[v] - heights[p] - heights[q] + heights[m]
    return Reconstruction(reps, classes, ancestor, edges, heights,
                          [max(Fraction(0), x) for x in raw], raw,
                          [classes[i, i] for i in range(n)])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, required=True)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    labels: list[Hashable] = data["labels"]
    if len(labels) != len(set(labels)):
        raise ValueError("Observation labels must be distinct")
    result = reconstruct(data["distances"], labels.index(data["root"]), Fraction(data["epsilon"]))
    print(json.dumps({
        "vertices": [{"id": i, "representative": [labels[a], labels[b]],
                      "height": str(result.heights[i]), "origin": str(result.origins[i])}
                     for i, (a, b) in enumerate(result.representatives)],
        "edges": sorted(result.edges),
        "observations": {str(label): result.observed_vertices[i] for i, label in enumerate(labels)},
    }, indent=2))


if __name__ == "__main__":
    main()
