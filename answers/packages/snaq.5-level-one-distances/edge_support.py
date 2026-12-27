"""Strict structural edge support for a simple binary level-one graph.

An edge is a pair of integer vertex IDs. Its order indicates the arrow for
edges listed in hybrid_arcs. This checks the simple cactus input conventions
and computes the manuscript's bridge and cycle keys. It does not orient an
arbitrary network or infer a network from sequence data.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable


def _pair(a: int, b: int) -> tuple[int, int]:
    return min(a, b), max(a, b)


@dataclass(frozen=True)
class Network:
    edges: tuple[tuple[int, int], ...]
    taxa: dict[int, str]
    hybrid_arcs: tuple[tuple[int, int], ...] = ()


def edge_keys(network: Network, semidirected: bool = True) -> dict[tuple[int, int], tuple]:
    """Return the reference edge keys indexed by the unordered input edges."""
    edges = {_pair(a, b) for a, b in network.edges}
    if any(a == b for a, b in edges) or len(edges) != len(network.edges):
        raise ValueError("the whole-edge scheme requires simple cycles")
    adj: dict[int, set[int]] = {}
    for a, b in edges:
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)
    if len(network.taxa) < 3 or len(set(network.taxa.values())) != len(network.taxa):
        raise ValueError("at least three distinct taxa are required")
    if set(network.taxa) != {v for v in adj if len(adj[v]) == 1}:
        raise ValueError("labels must be assigned exactly to degree-one vertices")
    if any(len(adj[v]) != 3 for v in adj.keys() - network.taxa.keys()):
        raise ValueError("nonleaves must have degree three")

    # Iterative depth-first search avoids stack depth limits on caterpillars.
    root = next(iter(adj))
    discovered = {root: 0}
    low = {root: 0}
    stack = [(root, None, iter(adj[root]))]
    bridges = set()
    while stack:
        v, parent, neighbors = stack[-1]
        u = next(neighbors, None)
        if u is None:
            stack.pop()
            if parent is not None:
                if low[v] > discovered[parent]:
                    bridges.add(_pair(parent, v))
                low[parent] = min(low[parent], low[v])
        elif u != parent:
            if u not in discovered:
                discovered[u] = low[u] = len(discovered)
                stack.append((u, v, iter(adj[u])))
            else:
                low[v] = min(low[v], discovered[u])
    if len(discovered) != len(adj):
        raise ValueError("the graph must be connected")

    cycle_adj = {v: [] for v in adj}
    for a, b in edges - bridges:
        cycle_adj[a].append(b)
        cycle_adj[b].append(a)
    if any(len(ns) not in (0, 2) for ns in cycle_adj.values()):
        raise ValueError("cycles must be vertex-disjoint")

    arc_by_edge = {}
    if semidirected:
        for a, b in network.hybrid_arcs:
            e = _pair(a, b)
            if e not in edges - bridges or e in arc_by_edge:
                raise ValueError("hybrid arcs must be distinct cycle edges")
            arc_by_edge[e] = b
    taxa = sorted(network.taxa.items(), key=lambda pair: pair[1])

    def component(start: int, blocked: set[tuple[int, int]]) -> set[int]:
        reached = {start}
        pending = [start]
        while pending:
            v = pending.pop()
            for u in adj[v]:
                if u not in reached and _pair(u, v) not in blocked:
                    reached.add(u)
                    pending.append(u)
        return reached

    keys = {}
    for a, b in bridges:
        side = component(a, {(a, b)})
        left = tuple(name for v, name in taxa if v in side)
        right = tuple(name for v, name in taxa if v not in side)
        keys[a, b] = ("bridge", tuple(sorted((left, right))))

    seen = set()
    for start, neighbors in cycle_adj.items():
        if not neighbors or start in seen:
            continue
        order = [start]
        previous, current = start, neighbors[0]
        while current != start:
            order.append(current)
            a, b = cycle_adj[current]
            previous, current = current, a if a != previous else b
        seen.update(order)
        cycle_edges = {_pair(a, b) for a, b in zip(order, order[1:] + order[:1])}
        vertex_block = {
            u: v for v in order for u in component(v, cycle_edges)
        }
        blocks = {v: [] for v in order}
        for v, name in taxa:
            blocks[vertex_block[v]].append(name)
        ordered_blocks = [tuple(blocks[v]) for v in order]
        cut = min(range(len(order)), key=ordered_blocks.__getitem__)
        circular = ordered_blocks[cut:] + ordered_blocks[:cut]
        if circular[1] > circular[-1]:
            circular[1:] = reversed(circular[1:])
        signature = tuple(circular)
        block_id = {block: i for i, block in enumerate(signature)}
        port = {v: block_id[tuple(blocks[v])] for v in order}
        hybrid = None
        if semidirected:
            victims = [arc_by_edge[e] for e in cycle_edges if e in arc_by_edge]
            if len(victims) != 2 or victims[0] != victims[1]:
                raise ValueError("each cycle must have both arrows into one hybrid")
            hybrid = port[victims[0]]
        for a, b in cycle_edges:
            endpoints = _pair(port[a], port[b])
            keys[a, b] = ("cycle", signature, hybrid, endpoints)
    return keys


def support(
    reference: Network,
    weighted_sample: Iterable[tuple[Network, int | Fraction]],
    semidirected: bool = True,
) -> dict[tuple[int, int], Fraction]:
    """Compute exact weighted support, with integer or rational weights."""
    reference_keys = edge_keys(reference, semidirected)
    reference_taxa = set(reference.taxa.values())
    counts = Counter({key: Fraction(0) for key in reference_keys.values()})
    total = Fraction(0)
    for network, weight in weighted_sample:
        weight = Fraction(weight)
        if weight < 0 or set(network.taxa.values()) != reference_taxa:
            raise ValueError("use nonnegative weights and a common taxon set")
        for key in set(edge_keys(network, semidirected).values()) & counts.keys():
            counts[key] += weight
        total += weight
    if total <= 0:
        raise ValueError("the sample must have positive total weight")
    return {e: counts[key] / total for e, key in reference_keys.items()}
