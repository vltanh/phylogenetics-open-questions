#!/usr/bin/env python3
"""Exact retention of weighted, fixed-position alternative placement arcs.

Input is a JSON object with a rooted-tree edge list `backbone` and a list
`proposals` of {tail, head, weight, id?}. Attachment vertices must already be
subdivided into the backbone. Weights are nonnegative integers or rationals
(use strings such as "3/7" for exact fractional input).

Weights have an additive utility interpretation. Separately conditional SPRTA
scores do not specify a joint tree distribution.
"""

from __future__ import annotations

import argparse
import json
from fractions import Fraction
from pathlib import Path


def tree_intervals(backbone, extra_nodes=()):
    """Euler intervals of a rooted directed tree, without recursive traversal."""
    edges = [tuple(e) for e in backbone]
    if any(len(e) != 2 for e in edges) or len(set(edges)) != len(edges):
        raise ValueError("backbone edges must be distinct ordered pairs")
    vertices = set(extra_nodes)
    for u, v in edges:
        vertices.update((u, v))
    if not vertices:
        raise ValueError("the backbone is empty")
    children = {v: [] for v in vertices}
    indegree = dict.fromkeys(vertices, 0)
    for u, v in edges:
        children[u].append(v)
        indegree[v] += 1
    roots = [v for v in vertices if indegree[v] == 0]
    if len(roots) != 1 or any(indegree[v] != 1 for v in vertices if v not in roots):
        raise ValueError("backbone must have one root and one parent per other vertex")
    root = roots[0]
    tin, tout = {}, {}
    stack = [(root, False)]
    while stack:
        node, leaving = stack.pop()
        if leaving:
            tout[node] = len(tin)
            continue
        if node in tin:
            raise ValueError("backbone contains a directed cycle")
        tin[node] = len(tin)
        stack.append((node, True))
        stack.extend((child, False) for child in reversed(children[node]))
    if len(tin) != len(vertices):
        raise ValueError("backbone is disconnected or contains a directed cycle")
    return tin, tout


def interaction_graph(backbone, proposals):
    """e -> f iff head(e) reaches tail(f), allowing a zero-edge path."""
    endpoints = [p[k] for p in proposals for k in ("head", "tail")]
    tin, tout = tree_intervals(backbone, endpoints)
    result = [set() for _ in proposals]
    for e, p in enumerate(proposals):
        for f, q in enumerate(proposals):
            if tin[p["head"]] <= tin[q["tail"]] < tout[p["head"]]:
                result[e].add(f)
    return result


def strongly_connected_components(adjacency):
    """Iterative Kosaraju with deterministic vertex order."""
    n = len(adjacency)
    reverse = [set() for _ in range(n)]
    for u, row in enumerate(adjacency):
        for v in row:
            reverse[v].add(u)
    visited, order = set(), []
    for start in range(n):
        if start in visited:
            continue
        stack = [(start, False)]
        while stack:
            u, leaving = stack.pop()
            if leaving:
                order.append(u)
            elif u not in visited:
                visited.add(u)
                stack.append((u, True))
                stack.extend((v, False) for v in range(n - 1, -1, -1)
                             if v in adjacency[u] and v not in visited)
    components, seen = [], set()
    for start in reversed(order):
        if start in seen:
            continue
        component, stack = [], [start]
        seen.add(start)
        while stack:
            u = stack.pop()
            component.append(u)
            for v in range(n - 1, -1, -1):
                if v in reverse[u] and v not in seen:
                    seen.add(v)
                    stack.append(v)
        components.append(sorted(component))
    return components


def is_acyclic(adjacency, selected=None):
    """Kahn check including self-loops."""
    chosen = set(range(len(adjacency))) if selected is None else set(selected)
    indegree = {v: 0 for v in chosen}
    for u in chosen:
        for v in adjacency[u] & chosen:
            indegree[v] += 1
    stack = [v for v, degree in indegree.items() if degree == 0]
    removed = 0
    while stack:
        u = stack.pop()
        removed += 1
        for v in adjacency[u] & chosen:
            indegree[v] -= 1
            if indegree[v] == 0:
                stack.append(v)
    return removed == len(chosen)


def solve_component(adjacency, component, weights):
    """All acyclic induced subsets, by the last-vertex (sink) recurrence."""
    c = len(component)
    position = {v: i for i, v in enumerate(component)}
    out = [sum(1 << position[v] for v in adjacency[u] if v in position)
           for u in component]
    good = bytearray(1 << c)
    good[0] = 1
    score = [Fraction(0) for _ in range(1 << c)]
    best_score, best_mask = Fraction(0), 0
    for mask in range(1, 1 << c):
        low = mask & -mask
        p = low.bit_length() - 1
        score[mask] = score[mask ^ low] + weights[component[p]]
        candidates = mask
        while candidates:
            bit = candidates & -candidates
            i = bit.bit_length() - 1
            if not (out[i] & mask) and good[mask ^ bit]:
                good[mask] = 1
                break
            candidates ^= bit
        if good[mask] and (score[mask], mask) > (best_score, best_mask):
            best_score, best_mask = score[mask], mask
    return {component[i] for i in range(c) if best_mask & (1 << i)}, best_score


def maximum_retention(adjacency, weights):
    weights = [Fraction(str(w)) for w in weights]
    if len(adjacency) != len(weights) or any(w < 0 for w in weights):
        raise ValueError("one nonnegative weight is required per proposal")
    selected, total = set(), Fraction(0)
    components = strongly_connected_components(adjacency)
    for component in components:
        if len(component) == 1 and component[0] not in adjacency[component[0]]:
            chosen, value = {component[0]}, weights[component[0]]
        else:
            chosen, value = solve_component(adjacency, component, weights)
        selected.update(chosen)
        total += value
    return selected, total, components


def solve_document(document):
    proposals = document["proposals"]
    ids = [p.get("id", i) for i, p in enumerate(proposals)]
    if len(set(ids)) != len(ids):
        raise ValueError("proposal identifiers must be unique")
    adjacency = interaction_graph(document["backbone"], proposals)
    selected, score, components = maximum_retention(
        adjacency, [p["weight"] for p in proposals])
    return {
        "retained_weight": str(score),
        "retained": [proposals[i].get("id", i) for i in sorted(selected)],
        "discarded": [proposals[i].get("id", i)
                      for i in range(len(proposals)) if i not in selected],
        "individually_invalid": [proposals[i].get("id", i)
                                 for i in range(len(proposals)) if i in adjacency[i]],
        "interaction_arcs": [[u, v] for u, row in enumerate(adjacency) for v in range(len(proposals)) if v in row],
        "component_sizes": [len(c) for c in components],
        "acyclic": is_acyclic(adjacency, selected),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    print(json.dumps(solve_document(json.loads(args.input.read_text(), parse_float=str)), indent=2))


if __name__ == "__main__":
    main()
