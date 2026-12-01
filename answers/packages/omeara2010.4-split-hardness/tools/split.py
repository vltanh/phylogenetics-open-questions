#!/usr/bin/env python3
"""Exact species splitting for two neutral triplet-score normalizations.

Input JSON: {"genes": [["a","b","c"], ...], "weight": "1/2"}.
Each [a,b,c] is the rooted triplet ((a,b),c); repeated rows are distinct loci.
The default total-locus solver enumerates a vertex cover of the negative
coefficient graph, then solves nonnegative minimum cuts with rational arithmetic.
The represented-locus mode is an exponential exact reference oracle.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict, deque
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path


def validate(data):
    genes = [tuple(map(str, t)) for t in data["genes"]]
    if not genes or any(len(t) != 3 or len(set(t)) != 3 for t in genes):
        raise ValueError("Each locus must be a rooted triple on three distinct labels; data must be nonempty.")
    w = Q(data.get("weight", "1/2"))
    p = Q(data.get("null_match_probability", "1/3"))
    if not 0 <= w <= 1 or not 0 < p < 1:
        raise ValueError("Require 0 <= weight <= 1 and 0 < null_match_probability < 1.")
    return genes, w, p


def edge(a, b):
    return tuple(sorted((a, b)))


def coefficients(genes, w=Q(1, 2), p=Q(1, 3)):
    """Return constant and signed pair coefficients, exactly."""
    g = len(genes)
    if not g:
        raise ValueError("No loci")
    h = 1 / p - 1
    rows = Counter((edge(a, b), c) for a, b, c in genes)
    weights = defaultdict(Q)
    constant = Q(0)
    for (pair, c), r in rows.items():
        a, b = pair
        weights[pair] += (1 - w) * r
        q = r * (r - 1) // 2
        value = w * h * q / g
        constant += value
        for uv in combinations(sorted((a, b, c)), 2):
            weights[uv] -= value / 2
    return constant, {uv: z for uv, z in weights.items() if z}


def cut_value(weights, coloring):
    return sum((w for (u, v), w in weights.items() if coloring[u] != coloring[v]), Q(0))


def _maxflow_cut(vertices, capacities, source, sink):
    """Edmonds-Karp on exact rational capacities; source side is color zero."""
    residual = {v: {} for v in vertices}
    for (u, v), c in capacities.items():
        if c < 0:
            raise ValueError("Negative residual capacity")
        if u == v or c == 0:
            continue
        residual[u][v] = residual[u].get(v, Q(0)) + c
        residual[v].setdefault(u, Q(0))
    flow = Q(0)
    while True:
        parent = {source: None}
        queue = deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for v, c in residual[u].items():
                if c > 0 and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if sink not in parent:
            return flow, set(parent)
        v, amount = sink, None
        while parent[v] is not None:
            u = parent[v]
            amount = residual[u][v] if amount is None else min(amount, residual[u][v])
            v = u
        flow += amount
        v = sink
        while parent[v] is not None:
            u = parent[v]
            residual[u][v] -= amount
            residual[v][u] = residual[v].get(u, Q(0)) + amount
            v = u


def conditional_cut(labels, weights, pins):
    """Minimize signed cut when every negative edge has a pinned endpoint."""
    free = [v for v in labels if v not in pins]
    costs = {v: [Q(0), Q(0)] for v in free}
    fixed = Q(0)
    arcs = defaultdict(Q)
    source, sink = object(), object()
    for (u, v), w in weights.items():
        if u in pins and v in pins:
            fixed += w * (pins[u] != pins[v])
        elif u in pins:
            costs[v][1 - pins[u]] += w
        elif v in pins:
            costs[u][1 - pins[v]] += w
        else:
            if w < 0:
                raise ValueError("Negative edge has neither endpoint pinned")
            arcs[u, v] += w
            arcs[v, u] += w
    for v in free:
        a, b = costs[v]
        shift = min(a, b)
        fixed += shift
        arcs[source, v] += b - shift
        arcs[v, sink] += a - shift
    flow, reachable = _maxflow_cut([source, sink, *free], arcs, source, sink)
    coloring = {**pins, **{v: int(v not in reachable) for v in free}}
    value = fixed + flow
    if value != cut_value(weights, coloring):
        raise AssertionError("Residual-cut identity failed")
    return value, coloring


def negative_vertex_cover(weights):
    """Greedy cover, with no claim that its cardinality is minimum."""
    remaining = {uv for uv, w in weights.items() if w < 0}
    cover = set()
    while remaining:
        degree = Counter(v for uv in remaining for v in uv)
        v = min(degree, key=lambda v: (-degree[v], v))
        cover.add(v)
        remaining = {uv for uv in remaining if v not in uv}
    return sorted(cover)


def solve(genes, w=Q(1, 2), p=Q(1, 3), cover=None):
    labels = sorted({v for t in genes for v in t})
    constant, weights = coefficients(genes, w, p)
    cover = negative_vertex_cover(weights) if cover is None else list(dict.fromkeys(cover))
    if not set(cover) <= set(labels):
        raise ValueError("Cover contains an unknown label")
    if any(z < 0 and u not in cover and v not in cover for (u, v), z in weights.items()):
        raise ValueError("The supplied set does not cover all negative edges")
    anchor = labels[0]
    best = None
    flows = 0
    for bits in product((0, 1), repeat=len(cover)):
        base = dict(zip(cover, bits))
        if base.get(anchor, 0) != 0:
            continue
        base[anchor] = 0
        for opposite in labels[1:]:
            if base.get(opposite, 1) != 1:
                continue
            pins = {**base, opposite: 1}
            value, coloring = conditional_cut(labels, weights, pins)
            flows += 1
            candidate = (value, tuple(coloring[v] for v in labels))
            if best is None or candidate < best[0]:
                best = candidate, coloring
    if best is None:
        raise AssertionError("No nontrivial split")
    value, coloring = best[0][0], best[1]
    return {"score": str(constant + value), "constant": str(constant),
            "signed_cut": str(value), "species": [[v for v in labels if coloring[v] == b] for b in (0, 1)],
            "coloring": coloring, "negative_cover": cover, "cover_size": len(cover),
            "flow_subproblems": flows, "coefficients": [[u, v, str(z)] for (u, v), z in sorted(weights.items())]}


def clone_instance(graph, weight="1/2"):
    """Reduction from a simple undirected graph represented by a list of pairs."""
    graph = [edge(str(u), str(v)) for u, v in graph]
    if not graph or len(graph) != len(set(graph)) or any(u == v for u, v in graph):
        raise ValueError("Require a nonempty simple graph")
    genes = []
    for u, v in graph:
        t = ["x:" + u, "y:" + u, "x:" + v]
        genes.extend([t, t.copy()])
    return {"genes": genes, "weight": weight, "null_match_probability": "1/3",
            "construction": "default-weight Max-Cut reduction", "graph": graph}


def represented_score(genes, coloring, w=Q(1, 2), p=Q(1, 3)):
    """Exact triplet score using each species' represented-locus denominator."""
    counts = Counter((edge(a, b), c) for a, b, c in genes)
    duplication = sum(coloring[a] != coloring[b] for a, b, _ in genes)
    represented = [sum(any(coloring[v] == s for v in t) for t in genes) for s in (0, 1)]
    pairs = [0, 0]
    for (pair, c), r in counts.items():
        a, b = pair
        if coloring[a] == coloring[b] == coloring[c]:
            pairs[coloring[a]] += r * (r - 1) // 2
    structure = sum((Q(pairs[s], represented[s]) if represented[s] else Q(0)
                     for s in (0, 1)), Q(0)) * (1 / p - 1)
    return (1-w) * duplication + w * structure


def solve_represented(genes, w=Q(1, 2), p=Q(1, 3)):
    """Exponential reference oracle; the global-g flow algorithm does not apply here."""
    labels = sorted({v for t in genes for v in t})
    best = None
    assignments = 0
    for bits in product((0, 1), repeat=len(labels)-1):
        if not any(bits):
            continue
        coloring = dict(zip(labels, (0, *bits)))
        value = represented_score(genes, coloring, w, p)
        candidate = value, bits
        if best is None or candidate < best[0]:
            best = candidate, coloring
        assignments += 1
    value, coloring = best[0][0], best[1]
    return {"score": str(value), "species": [[v for v in labels if coloring[v] == s]
                                              for s in (0, 1)],
            "coloring": coloring, "normalization": "represented",
            "algorithm": "exhaustive_exact_reference", "assignments": assignments}


def padded_clone_instance(graph, cut_target):
    """Polynomial padding reduction for the represented-locus denominator, w=1/2."""
    base = clone_instance(graph)["graph"]
    m = len(base)
    if not isinstance(cut_target, int) or not 1 <= cut_target <= m:
        raise ValueError("cut_target must be an integer between 1 and the original edge count")
    padding = m*m + 1
    # Disjoint prefixes avoid collisions with arbitrary original label strings.
    padded = [("v:"+u, "v:"+v) for u, v in base]
    padded += [(f"p:{j}:0", f"p:{j}:1") for j in range(padding)]
    result = clone_instance(padded)
    total, t = len(padded), m-cut_target
    result.update({"normalization": "represented", "original_graph": base,
                   "cut_target": cut_target, "padding_edges": padding,
                   "score_threshold": str(Q(t, 2*(total-t))),
                   "construction": "padded default-weight Max-Cut reduction"})
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--cover", nargs="*", help="Optional vertex cover of negative coefficients")
    parser.add_argument("--make-gadget", action="store_true", help="Input has 'edges'; emit reduction data")
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    if args.make_gadget:
        if data.get("normalization", "global") == "represented":
            result = padded_clone_instance(data["edges"], data["cut_target"])
        else:
            result = clone_instance(data["edges"], data.get("weight", "1/2"))
    else:
        if data.get("normalization", "global") == "represented":
            if args.cover is not None:
                raise ValueError("--cover applies only to global normalization")
            result = solve_represented(*validate(data))
        elif data.get("normalization", "global") == "global":
            result = solve(*validate(data), cover=args.cover)
        else:
            raise ValueError("normalization must be global or represented")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
