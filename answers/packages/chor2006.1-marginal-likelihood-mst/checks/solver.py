"""Fit a symmetric-model phylogeny by an exact-key minimum spanning tree."""

from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path


@dataclass(frozen=True)
class Tree:
    leaf_vertices: tuple
    vertex_count: int
    edges: tuple


def entropy_spanning_tree(rows, states, counts):
    total = sum(counts)
    m = len(rows)
    distances = [[0]*m for _ in range(m)]
    for i, row in enumerate(rows):
        for j in range(i):
            d = sum(c for a, b, c in zip(row, rows[j], counts) if a != b)
            distances[i][j] = distances[j][i] = d

    def key(d):
        return min(states*d, (states-1)*total)

    remaining = set(range(1, m))
    best = {i: (key(distances[0][i]), 0) for i in remaining}
    edges = []
    while remaining:
        v = min(remaining, key=lambda i: (best[i], i))
        remaining.remove(v)
        _, u = best[v]
        p = min(Fraction(distances[u][v], total), Fraction(states-1, states)) if total else Fraction(0)
        edges.append((u, v, p))
        for w in remaining:
            best[w] = min(best[w], (key(distances[v][w]), v))
    return edges


def phylogenetic_lift(m, spanning):
    graph = [{} for _ in range(m)]
    for a, b, p in spanning:
        graph[a][b] = graph[b][a] = p
    leaves = []
    for a in range(m):
        if len(graph[a]) <= 1:
            leaves.append(a)
        else:
            b = len(graph)
            graph.append({a: Fraction(0)})
            graph[a][b] = Fraction(0)
            leaves.append(b)
    for a in range(len(graph)):
        while len(graph[a]) > 3:
            b = len(graph)
            graph.append({a: Fraction(0)})
            for w in sorted(graph[a])[-2:]:
                p = graph[a].pop(w)
                graph[w].pop(a)
                graph[b][w] = graph[w][b] = p
            graph[a][b] = Fraction(0)
    return Tree(tuple(leaves), len(graph), tuple((a, b, p) for a, row in enumerate(graph)
                                                for b, p in sorted(row.items()) if a < b))


def fit(rows, states=2, counts=None):
    if type(states) is not int or states < 2:
        raise ValueError("states must be an integer of at least two")
    if not rows:
        raise ValueError("at least one taxon is required")
    width = len(rows[0])
    if any(len(row) != width for row in rows):
        raise ValueError("rows must have equal length")
    if any(type(value) is not int or not 0 <= value < states for row in rows for value in row):
        raise ValueError("rows must contain observed integer state labels in range")
    if counts is None:
        counts = [1]*width
    if len(counts) != width or any(type(c) is not int or c < 0 for c in counts):
        raise ValueError("counts must be nonnegative integers, one for each column")
    return phylogenetic_lift(len(rows), entropy_spanning_tree(rows, states, counts))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON object with rows and optional states and counts")
    args = parser.parse_args()
    tree = fit(**json.loads(args.input.read_text()))
    print(json.dumps({"leaf_vertices": tree.leaf_vertices, "vertex_count": tree.vertex_count,
                      "edges": [{"u": a, "v": b, "numerator": p.numerator, "denominator": p.denominator}
                                for a, b, p in tree.edges]}, indent=2))


if __name__ == "__main__":
    main()
