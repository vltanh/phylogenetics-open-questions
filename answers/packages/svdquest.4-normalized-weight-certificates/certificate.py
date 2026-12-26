#!/usr/bin/env python3
"""Exact certificates for a supplied finite family of binary candidate trees.

The mathematical certificate is valid for arbitrary candidate families. This transparent
reference implementation enumerates the *supplied* trees; it is not an unconstrained tree
search. Positive rational evidence intervals and regularized reciprocal score intervals
are supported without floating-point arithmetic.
"""

from __future__ import annotations

import argparse
from collections import deque
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path


def fraction(value):
    if isinstance(value, bool) or isinstance(value, float):
        raise ValueError("Use integers or rational strings, never binary floats.")
    return F(value)


def read_box(data):
    kind = data.get("transform", {}).get("kind", "positive-evidence")
    if kind not in {"positive-evidence", "reciprocal"}:
        raise ValueError("Exact modes are positive-evidence and reciprocal.")
    offset = fraction(data.get("transform", {}).get("offset", "1"))
    if kind == "reciprocal" and offset <= 0:
        raise ValueError("The reciprocal offset must be positive.")
    lo, hi = [], []
    for row in data["intervals"]:
        if len(row) != 3:
            raise ValueError("Every quartet needs exactly three intervals.")
        left, right = [], []
        for interval in row:
            if len(interval) != 2:
                raise ValueError("An interval needs its lower and upper endpoints.")
            a, b = map(fraction, interval)
            if a > b:
                raise ValueError("Interval endpoints are reversed.")
            if kind == "reciprocal":
                if a < 0:
                    raise ValueError("SVD score intervals must be nonnegative.")
                a, b = 1 / (b + offset), 1 / (a + offset)
            if a <= 0:
                raise ValueError("Evidence intervals must have positive lower endpoints.")
            left.append(a)
            right.append(b)
        lo.append(left)
        hi.append(right)
    return lo, hi


def graph_distances(taxa, edges):
    """Validate a literal unrooted binary tree and compute leaf-to-leaf distances."""
    if len(taxa) < 4 or len(set(taxa)) != len(taxa):
        raise ValueError("At least four distinct taxa are required.")
    adj, seen_edges = {}, set()
    for edge in edges:
        if len(edge) != 2:
            raise ValueError("An edge needs two vertex labels.")
        a, b = edge
        if not isinstance(a, str) or not isinstance(b, str) or a == b:
            raise ValueError("Vertex labels must be distinct strings along an edge.")
        key = frozenset(edge)
        if key in seen_edges:
            raise ValueError("Duplicate edge.")
        seen_edges.add(key)
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)
    if not adj:
        raise ValueError("Empty graph.")
    visited, todo = set(), [next(iter(adj))]
    while todo:
        a = todo.pop()
        if a not in visited:
            visited.add(a)
            todo.extend(adj[a] - visited)
    if len(visited) != len(adj) or len(seen_edges) != len(adj) - 1:
        raise ValueError("The candidate graph must be a connected tree.")
    if {v for v in adj if len(adj[v]) == 1} != set(taxa):
        raise ValueError("Tree leaves must be exactly the listed taxa.")
    if any(len(neighbors) != (1 if v in taxa else 3) for v, neighbors in adj.items()):
        raise ValueError("The candidate must be unrooted and binary.")
    distances = {}
    for taxon in taxa:
        distances[taxon] = {taxon: 0}
        queue = deque([taxon])
        while queue:
            a = queue.popleft()
            for b in adj[a]:
                if b not in distances[taxon]:
                    distances[taxon][b] = distances[taxon][a] + 1
                    queue.append(b)
    return distances


def quartet_profile(taxa, edges, quartets):
    d = graph_distances(taxa, edges)
    result = []
    for q in quartets:
        if len(q) != 4 or len(set(q)) != 4 or not set(q) <= set(taxa):
            raise ValueError("Each quartet must have four distinct listed taxa.")
        a, b, c, e = q
        sums = [d[a][b] + d[c][e], d[a][c] + d[b][e], d[a][e] + d[b][c]]
        minimum = min(sums)
        if sums.count(minimum) != 1:
            raise ValueError("Unresolved quartet in a binary tree.")
        result.append(sums.index(minimum))
    return result


def normalized(row):
    denominator = sum(row, F(0))
    return [x / denominator for x in row]


def row_witness(lo, hi, target, rival):
    """Lemma 2.1; also returns a feasible row when target == rival."""
    return [lo[j] if j == target else hi[j] if j == rival else
            lo[j] if lo[target] <= hi[rival] else hi[j] for j in range(3)]


def row_bound(lo, hi, target, rival):
    w = normalized(row_witness(lo, hi, target, rival))
    return w[rival] - w[target]


def evaluate(lo, hi, target_profile, candidates):
    """Candidates is a name -> profile map. Distinct names are never deduplicated."""
    envelope = [[row_bound(l, h, a, b) for b in range(3)]
                for l, h, a in zip(lo, hi, target_profile)]
    bounds = {name: sum((envelope[q][j] for q, j in enumerate(profile)), F(0))
              for name, profile in candidates.items()}
    return envelope, bounds


def solve(data):
    taxa = data["taxa"]
    quartets = data.get("quartets", list(map(list, combinations(taxa, 4))))
    if len({tuple(sorted(q)) for q in quartets}) != len(quartets):
        raise ValueError("Repeated quartet supports are not accepted by this interface.")
    lo, hi = read_box(data)
    if len(lo) != len(quartets):
        raise ValueError("There must be one interval row per quartet.")
    candidates = {}
    for candidate in data["candidates"]:
        name = candidate["name"]
        if name in candidates:
            raise ValueError("Candidate names must be distinct.")
        candidates[name] = quartet_profile(taxa, candidate["edges"], quartets)
    target = data["target"]
    if target not in candidates:
        raise ValueError("The target must be in the supplied candidate family.")
    target_profile = candidates[target]
    envelope, bounds = evaluate(lo, hi, target_profile, candidates)
    rivals = [name for name in candidates if name != target]
    worst = max(rivals, key=bounds.__getitem__) if rivals else None
    robust_unique = worst is None or bounds[worst] < 0
    robust_optimal = worst is None or bounds[worst] <= 0
    report = {
        "scope": "exactly the supplied candidate trees and independent evidence intervals",
        "candidate_count": len(candidates),
        "quartet_count": len(quartets),
        "target": target,
        "robust_unique": robust_unique,
        "robust_optimal_allowing_ties": robust_optimal,
        "maximum_rival_advantage": None if worst is None else str(bounds[worst]),
        "worst_rival": worst,
        "candidate_worst_advantages": {name: str(value) for name, value in bounds.items()},
        "adversarial_weights": [[str(value) for value in row] for row in envelope],
        "quartets": quartets,
    }
    # Every binary candidate chooses one entry of every row.  Adding a row constant
    # therefore gives a nonnegative table with exactly the same ranking (Lemma 4.1).
    report["nonnegative_oracle_weights"] = [[str(value - min(row)) for value in row]
                                            for row in envelope]
    if worst is not None:
        scenario = [row_witness(l, h, a, b) for l, h, a, b in
                    zip(lo, hi, target_profile, candidates[worst])]
        report["attaining_evidence_scenario"] = [[str(x) for x in row] for row in scenario]
        actual = sum((normalized(row)[b] - normalized(row)[a]
                      for row, a, b in zip(scenario, target_profile, candidates[worst])), F(0))
        if actual != bounds[worst]:
            raise AssertionError("Internal witness mismatch.")
        if data.get("transform", {}).get("kind") == "reciprocal":
            offset = fraction(data["transform"].get("offset", "1"))
            report["attaining_raw_score_scenario"] = [
                [str(1 / x - offset) for x in row] for row in scenario]
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = solve(json.loads(args.input.read_text()))
    text = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
