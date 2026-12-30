#!/usr/bin/env python3
"""Exact centered-square inference on small inputs.

The solver enumerates binary trees. Use --weights-only to export the transformed
table. Entries in each row are ab|cd, ac|bd, ad|bc for its quartet order.
"""
import argparse
from collections import deque
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path
from math import comb

from independent_graft import trees, distances, pairings, topology


def transformed_table(data, mode, reference=None):
    labels = data["taxa"]
    if len(set(labels)) != len(labels) or len(labels) < 4:
        raise ValueError("At least four distinct taxon labels are required")
    index = {label: i for i, label in enumerate(labels)}
    table = {}
    for row in data["quartets"]:
        original = tuple(index[label] for label in row["taxa"])
        if len(original) != 4 or len(set(original)) != 4:
            raise ValueError("Each row must have four distinct taxa")
        q = tuple(sorted(original))
        if q in table:
            raise ValueError("Duplicate quartet row")
        if "counts" in row:
            counts = row["counts"]
            if len(counts) != 3 or any(type(k) is not int or k < 0 for k in counts):
                raise ValueError("Counts must be three nonnegative integers")
            m = sum(counts)
            if m < (2 if mode == "unbiased" else 1):
                raise ValueError("Insufficient count total")
            if mode == "unbiased":
                weights = [9 * F(k * (k - 1), m * (m - 1)) - 6 * F(k, m) + 1
                           for k in counts]
            else:
                weights = [(3 * F(k, m) - 1) ** 2 for k in counts]
        else:
            if mode == "unbiased":
                raise ValueError("Unbiased mode requires counts")
            ps = [F(str(x)) for x in row["cf"]]
            if len(ps) != 3 or any(p < 0 for p in ps) or sum(ps) != 1:
                raise ValueError("CFs must be nonnegative and sum exactly to one")
            weights = [(3 * p - 1) ** 2 for p in ps]
        out = [None, None, None]
        canonical = pairings(q)
        for i, (x, y) in enumerate(pairings(original)):
            partition = frozenset((frozenset(x), frozenset(y)))
            j = next(j for j, (u, v) in enumerate(canonical)
                     if partition == frozenset((frozenset(u), frozenset(v))))
            out[j] = weights[i]
        table[q] = out
    if reference is None:
        if len(table) != comb(len(labels), 4):
            raise ValueError("Provide every quartet for the full objective")
    else:
        if not 0 <= reference < len(labels):
            raise ValueError("Reference leaf index is out of range")
        others = [i for i in range(len(labels)) if i != reference]
        if any(tuple(sorted((*triple, reference))) not in table
               for triple in combinations(others, 3)):
            raise ValueError("Provide every quartet containing the reference leaf")
    return labels, table


def adjacency(edges):
    graph = {}
    for edge in edges:
        a, b = sorted(edge)
        graph.setdefault(a, []).append(b)
        graph.setdefault(b, []).append(a)
    return graph


def internal_splits(edges, n):
    graph = adjacency(edges)
    splits = set()
    for edge in edges:
        a, b = sorted(edge)
        seen = {a}
        queue = deque([a])
        while queue:
            u = queue.popleft()
            for v in graph[u]:
                if frozenset((u, v)) != edge and v not in seen:
                    seen.add(v)
                    queue.append(v)
        left = tuple(i for i in range(n) if i in seen)
        right = tuple(i for i in range(n) if i not in seen)
        if min(len(left), len(right)) >= 2:
            splits.add(min(left, right))
    return splits


def newick(edges, labels):
    graph = adjacency(edges)
    n = len(labels)
    root = min(v for v in graph if v >= n)

    def visit(v, parent):
        if v < n:
            return "'" + str(labels[v]).replace("'", "''") + "'"
        return "(" + ",".join(visit(w, v) for w in sorted(graph[v]) if w != parent) + ")"

    return visit(root, None) + ";"


def exact_infer(labels, table, max_taxa=8):
    n = len(labels)
    if n > max_taxa:
        raise ValueError(f"Exponential solver limited to {max_taxa} taxa. Use --weights-only")
    best = None
    exemplar = None
    optimum_count = 0
    shared = set()
    examined = 0
    for edges in trees(n):
        d = distances(edges, n)
        value = sum((weights[topology(d, q)] for q, weights in table.items()), F())
        examined += 1
        if best is None or value > best:
            best, exemplar, optimum_count = value, edges, 1
            shared = internal_splits(edges, n)
        elif value == best:
            optimum_count += 1
            shared &= internal_splits(edges, n)
    return {"score": str(best), "one_optimum": newick(exemplar, labels),
            "optimal_trees": optimum_count, "trees_examined": examined,
            "splits_shared_by_all_optima": [[labels[i] for i in side] for side in sorted(shared)],
            "scope": "Exact optimum over binary trees. Bridge retention needs the population assumptions. This program ends at the starting tree."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--mode", choices=["plugin", "unbiased"], default="plugin")
    parser.add_argument("--weights-only", action="store_true")
    parser.add_argument("--max-taxa", type=int, default=8)
    args = parser.parse_args()
    labels, table = transformed_table(json.loads(args.input.read_text()), args.mode)
    if args.weights_only:
        result = {"taxa": labels, "weights": [
            {"taxa": [labels[i] for i in q], "weights": list(map(str, weights))}
            for q, weights in sorted(table.items())]}
    else:
        result = exact_infer(labels, table, args.max_taxa)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
