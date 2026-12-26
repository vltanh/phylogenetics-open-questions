#!/usr/bin/env python3
"""Exact simultaneous phylofactor scores for rational fitted log-abundance vectors.

Rows are taxa, columns are fitted-effect coordinates.  The original count table
must first be log-transformed and projected onto a fixed least-squares metadata
design (with the intercept removed).  This module does not estimate that design.

CLI: python checks/solver.py --effects 0 0 2 3 4 --cuts 2
     python checks/solver.py --json instance.json --cuts 2
JSON format: {"vectors": [[...], ...]}; numbers may be rational strings.
"""

from __future__ import annotations

import argparse
import itertools
import json
from fractions import Fraction as Q
from pathlib import Path
from typing import Iterable, Sequence


def rational_vectors(values: Sequence[Sequence]) -> list[tuple[Q, ...]]:
    x = [tuple(Q(str(v)) for v in row) for row in values]
    if not x or not x[0] or any(len(row) != len(x[0]) for row in x):
        raise ValueError("A nonempty rectangular matrix is required")
    return x


def stats(x: Sequence[Sequence[Q]], group: Iterable[int]):
    group = tuple(group)
    sums = tuple(sum((x[i][j] for i in group), Q()) for j in range(len(x[0])))
    squares = sum((v * v for i in group for v in x[i]), Q())
    return len(group), sums, squares


def potential(x, group) -> Q:
    count, sums, _ = stats(x, group)
    return sum((v * v for v in sums), Q()) / count if count else Q()


def scatter(x, group) -> Q:
    count, sums, squares = stats(x, group)
    return squares - sum((v * v for v in sums), Q()) / count if count else Q()


def split_gain(x, left, right) -> Q:
    """Direct squared ILR gain, without taking square roots."""
    a, s, _ = stats(x, left)
    b, t, _ = stats(x, right)
    if not a or not b:
        raise ValueError("Both bins must contain taxa")
    return Q(a * b, a + b) * sum(((u / a - v / b) ** 2 for u, v in zip(s, t)), Q())


def star_gain(x, residual) -> Q:
    return scatter(x, range(len(x))) - scatter(x, residual)


def optimal_scalar_star(values: Sequence, cuts: int) -> dict:
    """O(n log n) comparisons plus O(n) arithmetic for a prescribed cut count.

    Sorting keeps original taxon labels; ties are resolved by those labels.
    The residual always contains at least one taxon (0 <= cuts < n).
    """
    x = [Q(str(v)) for v in values]
    n = len(x)
    if not 0 <= cuts < n:
        raise ValueError("Require 0 <= cuts < number of taxa")
    r = n - cuts
    order = sorted(range(n), key=lambda i: (x[i], i))
    p, q = [Q()], [Q()]
    for i in order:
        p.append(p[-1] + x[i])
        q.append(q[-1] + x[i] ** 2)
    best = None
    for a in range(n - r + 1):
        b = a + r
        cost = q[b] - q[a] - (p[b] - p[a]) ** 2 / r
        candidate = (cost, a)
        if best is None or candidate < best:
            best = candidate
    cost, a = best
    keep = [False] * n
    for i in order[a : a + r]:
        keep[i] = True
    residual = tuple(i for i in range(n) if keep[i])
    whole = q[-1] - p[-1] ** 2 / n
    return {"residual": residual, "cuts": tuple(i for i in range(n) if not keep[i]),
            "gain": whole - cost, "residual_scatter": cost, "windows": n - r + 1}


def optimal_vector_star(x, cuts: int) -> dict:
    """Exact reference search; combinatorial, not a polynomial-time solver."""
    n = len(x)
    if not 0 <= cuts < n:
        raise ValueError("Require 0 <= cuts < number of taxa")
    cost, residual = min((scatter(x, r), r) for r in itertools.combinations(range(n), n - cuts))
    return {"residual": residual, "cuts": tuple(i for i in range(n) if i not in residual),
            "gain": scatter(x, range(n)) - cost, "residual_scatter": cost}


def greedy_star(x, cuts: int) -> dict:
    remaining, order = set(range(len(x))), []
    for _ in range(cuts):
        before = scatter(x, remaining)
        gains = [(before - scatter(x, remaining - {i}), -i) for i in remaining]
        gain, neg_i = max(gains)
        i = -neg_i
        order.append((i, gain))
        remaining.remove(i)
    return {"residual": tuple(sorted(remaining)), "steps": order,
            "gain": star_gain(x, remaining), "residual_scatter": scatter(x, remaining)}


def graph_features(n: int, edges: Iterable[tuple[int, int]]) -> list[tuple[Q, ...]]:
    adj = {tuple(sorted(e)) for e in edges}
    if any(not 0 <= a < b < n for a, b in adj):
        raise ValueError("Require loopless graph edges with vertices 0,...,n-1")
    x = []
    for i in range(n):
        row = []
        for a in range(n):
            for b in range(n):
                e = tuple(sorted((a, b))) in adj
                row.extend((Q(i == a) + Q(e and i == b), Q(i == a and not e)))
        x.append(tuple(row))
    return x


def paired_counts(x) -> list[tuple[int, ...]]:
    """Taxon-major output; transposing yields the 4*n*n sample rows in the reduction."""
    if any(v not in (0, 1) for row in x for v in row):
        raise ValueError("Require binary feature values")
    return [tuple([1 + int(v) for v in row] + [2 - int(v) for v in row]) for row in x]


def connected_bins(n_vertices: int, edges, cuts, taxon_vertices):
    """Leaf bins of a tree after deleting edges; empty internal components are excluded."""
    cutset = set(cuts)
    adjacency = [[] for _ in range(n_vertices)]
    for j, (a, b) in enumerate(edges):
        if j not in cutset:
            adjacency[a].append(b)
            adjacency[b].append(a)
    remaining, result = set(range(n_vertices)), []
    taxa_at = {v: i for i, v in enumerate(taxon_vertices)}
    while remaining:
        stack, component = [min(remaining)], set()
        while stack:
            v = stack.pop()
            if v in component:
                continue
            component.add(v)
            stack.extend(adjacency[v])
        remaining -= component
        bin_taxa = tuple(sorted(taxa_at[v] for v in component if v in taxa_at))
        if bin_taxa:
            result.append(bin_taxa)
    return tuple(sorted(result))


def optimal_tree_partition(x, n_vertices, edges, taxon_vertices, cuts):
    """Enumerate cut sets once each, rather than all ordered factor sequences.

    Only cut sets inducing cuts+1 nonempty taxon bins are valid.  This reference
    solver is exponential when the number of selected factors varies.
    """
    if len(edges) != n_vertices - 1 or len(taxon_vertices) != len(x):
        raise ValueError("Require a tree and one vertex for every taxon")
    initial = potential(x, range(len(x)))
    feasible = []
    for selected in itertools.combinations(range(len(edges)), cuts):
        bins = connected_bins(n_vertices, edges, selected, taxon_vertices)
        if len(bins) != cuts + 1:
            continue
        score = sum((potential(x, b) for b in bins), Q()) - initial
        feasible.append((score, selected, bins))
    if not feasible:
        raise ValueError("No feasible factor set at this budget")
    score, selected, bins = max(feasible, key=lambda t: (t[0], tuple(-i for i in t[1])))
    return {"gain": score, "edges": selected, "bins": bins, "feasible_cut_sets": len(feasible)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    source = p.add_mutually_exclusive_group(required=True)
    source.add_argument("--effects", nargs="+")
    source.add_argument("--json", type=Path)
    p.add_argument("--cuts", type=int, required=True)
    args = p.parse_args()
    if args.effects is not None:
        result = optimal_scalar_star(args.effects, args.cuts)
    else:
        data = json.loads(args.json.read_text())
        x = rational_vectors(data["vectors"])
        if "tree_edges" in data:
            result = optimal_tree_partition(x, data["n_vertices"], data["tree_edges"],
                                            data["taxon_vertices"], args.cuts)
        elif len(x[0]) == 1:
            result = optimal_scalar_star([v[0] for v in x], args.cuts)
        else:
            result = optimal_vector_star(x, args.cuts)
    print(json.dumps(result, default=str, indent=2))


if __name__ == "__main__":
    main()
