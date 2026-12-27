#!/usr/bin/env python3
"""Exact counts and uniform combinatorial NJ-cone sampling for one binary tree.

Input JSON: {"edges": [[u,v],...]} with string or integer node identifiers.
Leaves have degree 1; internal vertices have degree 3.  No branch lengths needed.
Counts refer to full-dimensional agglomeration cones, not their spherical volumes.
"""
from __future__ import annotations
import argparse
from collections import defaultdict
from fractions import Fraction
from math import factorial, prod
import json
import random


def adjacency(edges):
    graph = defaultdict(set)
    seen = set()
    for u, v in edges:
        if u == v or frozenset((u, v)) in seen:
            raise ValueError("Loops and duplicate edges are not allowed")
        seen.add(frozenset((u, v)))
        graph[u].add(v)
        graph[v].add(u)
    graph = dict(graph)
    if len(graph) < 4 or len(seen) != len(graph) - 1:
        raise ValueError("Expected a tree with at least three leaves")
    reached, todo = set(), [next(iter(graph))]
    while todo:
        v = todo.pop()
        if v not in reached:
            reached.add(v)
            todo.extend(graph[v] - reached)
    if len(reached) != len(graph):
        raise ValueError("The input is disconnected")
    if any(len(ns) not in (1, 3) for ns in graph.values()):
        raise ValueError("Every vertex must have degree 1 or 3")
    return graph


def internal_skeleton(graph):
    core = {v for v in graph if len(graph[v]) == 3}
    return {v: graph[v] & core for v in graph if v in core}


def root_data(core, root):
    parent, order = {root: None}, [root]
    for v in order:
        for w in sorted(core[v], key=repr):
            if w != parent[v]:
                parent[w] = v
                order.append(w)
    sizes = {}
    for v in reversed(order):
        sizes[v] = 1 + sum(sizes[w] for w in core[v] if parent.get(w) == v)
    return parent, order, sizes


def cone_counts(core):
    """Linear arithmetic time; exact arbitrary precision integer operations."""
    m = len(core)
    if m == 0:
        raise ValueError("An internal skeleton cannot be empty")
    root = next(iter(core))
    parent, order, sizes = root_data(core, root)
    initial = factorial(m) // prod(sizes.values())
    roots = {root: initial}
    for v in order[1:]:
        num = roots[parent[v]] * sizes[v]
        assert num % (m - sizes[v]) == 0
        roots[v] = num // (m - sizes[v])
    raw = sum(roots.values())
    if m == 1:
        return {"taxa": 3, "raw_histories": 1, "cones": 1,
                "roots": roots, "terminal_edges": {}}
    assert raw % 2 == 0
    terminals = {}
    for v in order[1:]:
        num = roots[parent[v]] * sizes[v]
        assert num % (m - 1) == 0
        terminals[(parent[v], v)] = num // (m - 1)
    assert sum(terminals.values()) * 2 == raw
    return {"taxa": m + 2, "raw_histories": raw, "cones": raw // 2,
            "roots": roots, "terminal_edges": terminals}


def weighted_choice(rng, weighted):
    """Exact integer lottery; no floating-point probability normalization."""
    total = sum(w for _, w in weighted)
    k = rng.randrange(total)
    for item, w in weighted:
        if k < w:
            return item
        k -= w
    raise AssertionError("Unreachable")


def interleave(rng, sequences):
    """Choose a uniformly random order-preserving interleaving."""
    offsets = [0] * len(sequences)
    remaining = [len(s) for s in sequences]
    result = []
    while sum(remaining):
        i = weighted_choice(rng, list(enumerate(remaining)))
        result.append(sequences[i][offsets[i]])
        offsets[i] += 1
        remaining[i] -= 1
    return result


def sample_history(core, rng):
    data = cone_counts(core)
    root = weighted_choice(rng, list(data["roots"].items()))
    parent, order, _ = root_data(core, root)
    histories = {}
    for v in reversed(order):
        children = [histories[w] for w in sorted(core[v], key=repr)
                    if parent.get(w) == v]
        histories[v] = interleave(rng, children) + [v]
    return histories[root]


def sample_cone(core, seed=None):
    """Uniform among full-dimensional cones for this topology, not by volume."""
    history = sample_history(core, random.Random(seed))
    if len(history) == 1:
        return {"prefix": [], "terminal_vertex": history[0]}
    return {"prefix": history[:-2], "terminal_edge": sorted(history[-2:], key=repr)}


def cherry_history(graph, internal_order):
    """Translate a core pruning order to actual agglomerations of the full tree."""
    g = {v: set(ns) for v, ns in graph.items()}
    active = {v for v in g if len(g[v]) == 1}
    events = []
    for vertex in internal_order[:-1]:
        tips = sorted(g[vertex] & active, key=repr)
        if len(tips) != 2:
            raise ValueError("Not a valid internal-vertex pruning order")
        a, b = tips
        events.append((a, b, vertex))
        for tip in tips:
            g[vertex].remove(tip)
            del g[tip]
            active.remove(tip)
        active.add(vertex)
    if len(active) != 3:
        raise AssertionError("A complete history must finish at three boughs")
    return events, active


def q_scores(dist, labels):
    r = len(labels)
    sums = {a: sum(dist.get(frozenset((a, b)), 0) for b in labels if b != a)
            for a in labels}
    return {frozenset((a, b)): (r - 2) * dist[frozenset((a, b))] - sums[a] - sums[b]
            for i, a in enumerate(labels) for b in labels[i + 1:]}


def realizing_metric(graph, internal_order):
    """Construct an exact strict metric realizing every prescribed NJ decision.

    This is a constructive nonemptiness certificate.  Before the forced final
    complementary-pair tie, all chosen Q minima are unique.
    """
    events, active = cherry_history(graph, internal_order)
    labels = sorted(active, key=repr)
    dist = {frozenset((a, b)): Fraction(2) for i, a in enumerate(labels)
            for b in labels[i + 1:]}
    for a, b, z in reversed(events):
        others = [x for x in labels if x != z]
        lifted = {frozenset((x, y)): dist[frozenset((x, y))]
                  for i, x in enumerate(others) for y in others[i + 1:]}
        lifted[frozenset((a, b))] = Fraction(2)
        for x in others:
            lifted[frozenset((a, x))] = dist[frozenset((z, x))] + 1
            lifted[frozenset((b, x))] = dist[frozenset((z, x))] + 1
        labels = [a, b] + others
        q = q_scores(lifted, labels)
        M = 1 + max(abs(x) for x in q.values())
        for x in others:
            lifted[frozenset((a, x))] += M
            lifted[frozenset((b, x))] += M
        dist = lifted
    return dist


def json_result(data):
    return {"taxa": data["taxa"], "raw_histories": data["raw_histories"],
            "cones": data["cones"], "roots": [[v, k] for v, k in data["roots"].items()],
            "terminal_edges": [[u, v, k] for (u, v), k in data["terminal_edges"].items()]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree", help="JSON file containing an edges list")
    parser.add_argument("--sample", type=int, metavar="SEED")
    args = parser.parse_args()
    with open(args.tree) as f:
        edges = json.load(f)["edges"]
    graph = adjacency(edges)
    core = internal_skeleton(graph)
    result = json_result(cone_counts(core))
    if args.sample is not None:
        result["uniform_cone_sample"] = sample_cone(core, args.sample)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
