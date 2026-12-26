#!/usr/bin/env python3
"""Exact weighted quintet amalgamation over an admissible cluster family.

Inputs and scores use rational arithmetic. An omitted cluster family means the
unrestricted exponential search; guide trees provide a practical restriction.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path


def rational(x):
    if isinstance(x, (bool, float)):
        raise ValueError("Weights must be integers or rational strings.")
    value = Fraction(x)
    if value < 0:
        raise ValueError("Weights must be nonnegative.")
    return value


def tree_adjacency(taxa, edges):
    """Validate an actual unrooted binary tree, not a supplied split oracle."""
    adj, seen = {}, set()
    for edge in edges:
        if len(edge) != 2 or any(not isinstance(x, str) for x in edge):
            raise ValueError("Edges must have two string vertex labels.")
        a, b = edge
        if a == b or frozenset(edge) in seen:
            raise ValueError("Loops and repeated edges are not permitted.")
        seen.add(frozenset(edge))
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)
    if not adj:
        raise ValueError("An empty graph is not a tree.")
    visited, todo = set(), [next(iter(adj))]
    while todo:
        v = todo.pop()
        if v not in visited:
            visited.add(v)
            todo.extend(adj[v] - visited)
    if len(visited) != len(adj) or len(seen) != len(adj) - 1:
        raise ValueError("The graph must be a connected tree.")
    if {v for v in adj if len(adj[v]) == 1} != set(taxa):
        raise ValueError("Tree leaves must be exactly the specified taxa.")
    if any(len(ns) != (1 if v in taxa else 3) for v, ns in adj.items()):
        raise ValueError("Every internal vertex must have degree three.")
    return adj


def oriented_clusters(taxa, edges, anchor):
    adj = tree_adjacency(taxa, edges)
    bits = {name: 1 << i for i, name in enumerate(taxa)}
    root = next(iter(adj[anchor]))
    parents, order = {root: anchor}, [root]
    for v in order:
        for u in sorted(adj[v]):
            if u != parents[v]:
                parents[u] = v
                order.append(u)
    masks, clusters = {}, set()
    for v in reversed(order):
        masks[v] = bits.get(v, 0)
        for u in adj[v]:
            if parents.get(u) == v:
                masks[v] |= masks[u]
        clusters.add(masks[v])
    return clusters


def read_problem(data):
    taxa = data["taxa"]
    if len(taxa) < 3 or any(not isinstance(x, str) for x in taxa) or len(set(taxa)) != len(taxa):
        raise ValueError("At least three distinct string taxon names are required.")
    anchor = data.get("anchor", taxa[0])
    if anchor not in taxa:
        raise ValueError("The anchor must be a listed taxon.")
    bits = {name: 1 << i for i, name in enumerate(taxa)}
    full = (1 << len(taxa)) - 1
    top = full ^ bits[anchor]
    records = {}
    for q in data["quintets"]:
        left, middle, right = q["left"], q["middle"], q["right"]
        labels = left + [middle] + right
        if len(left) != 2 or len(right) != 2 or len(set(labels)) != 5 or not set(labels) <= set(taxa):
            raise ValueError("A quintet needs two disjoint pairs and one distinct middle taxon.")
        l, r = sum(bits[x] for x in left), sum(bits[x] for x in right)
        key = (min(l, r), bits[middle], max(l, r))
        records[key] = records.get(key, Fraction(0)) + rational(q.get("weight", 1))
    quintets = [(l, c, r, w) for (l, c, r), w in sorted(records.items()) if w]
    restricted = "allowed_clusters" in data or "guide_trees" in data
    allowed = {top} | {bit for name, bit in bits.items() if name != anchor}
    if "allowed_clusters" in data:
        for labels in data["allowed_clusters"]:
            if not labels or len(labels) != len(set(labels)) or not set(labels) <= (set(taxa) - {anchor}):
                raise ValueError("Allowed clusters must be nonempty distinct taxa excluding the anchor.")
            allowed.add(sum(bits[x] for x in labels))
    for guide in data.get("guide_trees", []):
        allowed.update(oriented_clusters(taxa, guide["edges"], anchor))
    if not restricted:
        mask = top
        while mask:
            allowed.add(mask)
            mask = (mask - 1) & top
    return taxa, anchor, full, top, quintets, allowed, restricted


def matches_center(q, parts):
    l, c, r = q[:3]
    lp = next((i for i, p in enumerate(parts) if l & p == l), None)
    rp = next((i for i, p in enumerate(parts) if r & p == r), None)
    cp = next((i for i, p in enumerate(parts) if c & p == c), None)
    return lp is not None and rp is not None and cp is not None and len({lp, rp, cp}) == 3


def tree_from_splits(taxa, anchor, top, choices):
    bits = {1 << i: name for i, name in enumerate(taxa)}
    occupied = set(taxa)
    edges, counter, vertices = [], 0, {}

    def vertex(mask):
        nonlocal counter
        if mask in bits:
            return bits[mask]
        if mask in vertices:
            return vertices[mask]
        while True:
            v = f"_quintet_internal_{counter}"
            counter += 1
            if v not in occupied:
                break
        occupied.add(v)
        vertices[mask] = v
        return v

    root = vertex(top)
    todo = [top]
    while todo:
        mask = todo.pop()
        if mask not in choices:
            continue
        for child in choices[mask]:
            edges.append([vertex(mask), vertex(child)])
            todo.append(child)
    edges.append([root, anchor])
    return edges


def solve(data):
    taxa, anchor, full, top, quintets, allowed, restricted = read_problem(data)
    scores, choices, chosen_local = {}, {}, {}
    local_evaluations = 0
    splits_examined = 0
    ordered = sorted(allowed, key=lambda a: (a.bit_count(), a))

    def local(parts):
        nonlocal local_evaluations
        local_evaluations += 1
        return sum((q[3] for q in quintets if matches_center(q, parts)), Fraction(0))

    def proper_submasks(a):
        b = (a - 1) & a
        while b:
            yield b
            b = (b - 1) & a

    for a in ordered:
        if a.bit_count() == 1:
            scores[a] = Fraction(0)
            continue
        best = None
        candidates = ordered if restricted else proper_submasks(a)
        for b in candidates:
            if restricted and b.bit_count() >= a.bit_count():
                break
            c = a ^ b
            if b & a != b or b >= c or c not in allowed or b not in scores or c not in scores:
                continue
            splits_examined += 1
            weight = local((b, c, full ^ a))
            candidate = scores[b] + scores[c] + weight
            if best is None or candidate > best:
                best, choices[a] = candidate, (b, c)
                chosen_local[a] = weight
        if best is not None:
            scores[a] = best
    if top not in scores:
        return {"feasible": False, "reason": "No binary tree uses only the supplied admissible clusters.",
                "candidate_cluster_count": len(allowed)}
    edges = tree_from_splits(taxa, anchor, top, choices)
    certificate = []
    todo = [top]
    while todo:
        a = todo.pop()
        if a in choices:
            b, c = choices[a]
            certificate.append({"cluster": a, "left": b, "right": c,
                                "local_weight": str(chosen_local[a]),
                                "subproblem_score": str(scores[a])})
            todo.extend((b, c))
    return {"feasible": True, "score": str(scores[top]), "taxa": taxa,
            "anchor": anchor, "edges": edges,
            "scope": "supplied admissible cluster family" if restricted else "all unrooted binary trees",
            "candidate_cluster_count": len(allowed), "nonzero_quintet_records": len(quintets),
            "admissible_splits_examined": splits_examined,
            "local_score_evaluations": local_evaluations,
            "certificate": certificate}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    print(json.dumps(solve(json.loads(args.input.read_text())), indent=2))


if __name__ == "__main__":
    main()
