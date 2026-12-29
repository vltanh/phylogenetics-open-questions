"""Recover a labelled TOM network using exact rational distance contrasts.

Supply a square matrix on a base containing the known root, every leaf and
every vertex with one child. Exact topology requires uniform distance error
at most epsilon and every positive originating weight above 4 epsilon.
"""

from __future__ import annotations

import argparse
import json
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

Pair = tuple[int, int]


@dataclass
class Classes(Mapping[Pair, int]):
    """A dense index for the classes of ordered observation pairs."""

    n: int
    ids: list[int]

    def __len__(self) -> int:
        return len(self.ids)

    def __iter__(self) -> Iterator[Pair]:
        for i in range(self.n):
            for j in range(self.n):
                yield i, j

    def __getitem__(self, key: Pair) -> int:
        i, j = key
        if not (0 <= i < self.n and 0 <= j < self.n):
            raise KeyError(key)
        return self.ids[i * self.n + j]


@dataclass
class Row:
    """Compute one entry on demand without materializing a square order table."""

    size: int
    entry: Callable[[int], bool]

    def __len__(self) -> int:
        return self.size

    def __getitem__(self, j: int) -> bool:
        if not 0 <= j < self.size:
            raise IndexError(j)
        return self.entry(j)


@dataclass
class Order:
    representatives: list[Pair]
    test: Callable[[Pair, int], bool]

    def __len__(self) -> int:
        return len(self.representatives)

    def __getitem__(self, i: int) -> Row:
        p = self.representatives[i]

        def below(j: int) -> bool:
            a, b = self.representatives[j]
            return self.test(p, a) and self.test(p, b)

        return Row(len(self), below)


@dataclass
class Reconstruction:
    representatives: list[Pair]
    candidate_classes: Classes
    ancestors: Order
    edges: set[Pair]
    heights: list[Fraction]
    origins: list[Fraction]
    raw_origins: list[Fraction]
    observed_vertices: list[int]


def partition(n: int, test: Callable[[Pair, int], bool]) -> tuple[Classes, list[Pair]]:
    """Refine observation signatures one column at a time."""
    classes = Classes(n, [0] * (n * n))
    reps: list[Pair] = []
    for column in range(n):
        new_id = [-1] * (2 * max(1, len(reps)))
        reps = []
        for k, pair in enumerate(classes):
            index = 2 * classes.ids[k] + int(test(pair, column))
            if new_id[index] == -1:
                new_id[index] = len(reps)
                reps.append(pair)
            classes.ids[k] = new_id[index]
    return classes, reps


def reconstruct(
    distances: Sequence[Sequence[Fraction]], root: int, epsilon: Fraction
) -> Reconstruction:
    """Use O(m³) arithmetic operations and O(m²) storage for m observations."""
    n = len(distances)
    epsilon = Fraction(epsilon)
    if not n or not 0 <= root < n or epsilon < 0:
        raise ValueError("A nonempty matrix, valid root and epsilon >= 0 are required")
    if any(len(row) != n for row in distances):
        raise ValueError("Distances must form a square matrix")
    d = [[Fraction(x) for x in row] for row in distances]
    g = [[(d[root][a] + d[root][b] - d[a][b]) / 2 for b in range(n)] for a in range(n)]
    tolerance = 2 * epsilon

    def test(pair: Pair, c: int) -> bool:
        a, b = pair
        threshold = g[a][b] - tolerance
        return threshold <= g[a][c] and threshold <= g[b][c]

    classes, reps = partition(n, test)
    ancestor = Order(reps, test)
    observations = [classes[i, i] for i in range(n)]
    if len(set(observations)) != n:
        raise ValueError("Distinct observations merged under the supplied tolerance")
    heights = [g[a][b] for a, b in reps]
    edges: set[Pair] = set()
    raw = [Fraction(0) for _ in reps]
    for v, (a, b) in enumerate(reps):
        if v == observations[root]:
            continue
        # If x meet c is below a meet b, it also equals (a meet b) meet c.
        options = [
            (u, x, c)
            for x in (a, b)
            for c in range(n)
            if (u := classes[x, c]) != v and ancestor[u][v]
        ]
        if not options:
            raise ValueError("A nonroot vertex has no candidate parent")
        p, x, c = max(options, key=lambda item: heights[item[0]])
        edges.add((p, v))
        raw[v] = heights[v] - g[x][c]
        remaining = [item for item in options if not ancestor[item[0]][p]]
        if remaining:
            q, y, e = max(remaining, key=lambda item: heights[item[0]])
            if any(not ancestor[u][q] for u, _, _ in remaining):
                raise ValueError("The parent scan detected an inconsistent order")
            edges.add((q, v))
            raw[v] += g[c][e] - g[y][e]
    return Reconstruction(
        reps,
        classes,
        ancestor,
        edges,
        heights,
        [max(Fraction(0), value) for value in raw],
        raw,
        observations,
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, required=True)
    args = parser.parse_args()
    data = json.loads(args.input.read_text(), parse_float=Fraction)
    labels = data["labels"]
    if not all(type(v) in (int, str) for v in labels):
        raise ValueError("Labels must be strings or integers")
    if len(labels) != len(set(map(str, labels))) or len(labels) != len(
        data["distances"]
    ):
        raise ValueError("Each matrix row needs a distinct printable observation label")
    epsilon = Fraction(data["epsilon"])
    result = reconstruct(data["distances"], labels.index(data["root"]), epsilon)
    print(
        json.dumps(
            {
                "vertices": [
                    {
                        "id": i,
                        "representative": [labels[a], labels[b]],
                        "height": str(result.heights[i]),
                        "origin": str(result.origins[i]),
                        "above_support_threshold": result.origins[i] > 3 * epsilon,
                    }
                    for i, (a, b) in enumerate(result.representatives)
                ],
                "edges": sorted(result.edges),
                "observations": {
                    str(label): result.observed_vertices[i]
                    for i, label in enumerate(labels)
                },
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
