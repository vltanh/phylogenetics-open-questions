#!/usr/bin/env python3
"""Exact robust combination of conditional marker profiles.

Population profiles / exact rational inputs only: the guarantee does not turn
finite noisy read counts into exact abundances. Each support entry is one marker;
equal supports at different indices remain separate observations.
"""
from collections import deque
from fractions import Fraction


def marker_paths(taxa, supports, source, target, number, erased=frozenset()):
    """Return ``number`` marker-disjoint paths, or None when no certificate exists.

    Standard integral augmenting-path max flow on split marker vertices. A path
    is a list of (marker index, source taxon, target taxon) triples.
    """
    taxa = tuple(taxa)
    if source == target:
        return [[] for _ in range(number)]
    if number < 1:
        raise ValueError("number must be positive")
    if len(set(taxa)) != len(taxa):
        raise ValueError("taxa must be distinct")
    taxon_set = set(taxa)
    if source not in taxon_set or target not in taxon_set:
        raise ValueError("source and target must be taxa")
    graph = {}
    original = {}

    def add(u, v, cap):
        graph.setdefault(u, {})[v] = cap
        graph.setdefault(v, {}).setdefault(u, 0)
        original[u, v] = cap

    infinity = len(supports) + 1
    for g, support in enumerate(supports):
        if not set(support) <= taxon_set:
            raise ValueError("marker support contains unknown taxon")
        if g in erased:
            continue
        gi, go = ("in", g), ("out", g)
        add(gi, go, 1)
        for t in set(support):
            add(("taxon", t), gi, infinity)
            add(go, ("taxon", t), infinity)
    start, finish = ("taxon", source), ("taxon", target)

    def bfs(adjacency):
        prev = {start: None}
        queue = deque([start])
        while queue:
            u = queue.popleft()
            for v, cap in adjacency.get(u, {}).items():
                if cap > 0 and v not in prev:
                    prev[v] = u
                    if v == finish:
                        return prev
                    queue.append(v)
        return None

    for _ in range(number):
        prev = bfs(graph)
        if prev is None:
            return None
        v = finish
        while v != start:
            u = prev[v]
            graph[u][v] -= 1
            graph[v][u] += 1
            v = u

    flow = {}
    for (u, v), cap in original.items():
        amount = cap - graph[u][v]
        if amount:
            flow.setdefault(u, {})[v] = amount
    paths = []
    for _ in range(number):
        prev = bfs(flow)
        if prev is None:
            raise AssertionError("integral flow failed to decompose")
        nodes, v = [], finish
        while v != start:
            nodes.append(v)
            u = prev[v]
            flow[u][v] -= 1
            v = u
        nodes.append(start)
        nodes.reverse()
        path = []
        for offset in range(0, len(nodes) - 1, 3):
            u, gi, go, v = nodes[offset:offset + 4]
            assert u[0] == v[0] == "taxon"
            assert gi[0] == "in" and go == ("out", gi[1])
            path.append((gi[1], u[1], v[1]))
        paths.append(path)
    assert len({g for p in paths for g, _, _ in p}) == sum(len(p) for p in paths)
    return paths


def calibrated_values(supports, profiles, efficiencies=None, erased=frozenset()):
    """Calibrate by known positive efficiencies; total gene scales cancel.

    Division by zero in a corrupted profile is assigned zero, as in Lean's
    total real field division. This never occurs in an uncorrupted positive
    population profile. Missing/flagged genes should instead be erased.
    """
    result = []
    for g, support in enumerate(supports):
        if g in erased:
            result.append({})
            continue
        support = tuple(support)
        corrected = {}
        for t in support:
            w = Fraction(1 if efficiencies is None else efficiencies[g][t])
            if w <= 0:
                raise ValueError("efficiencies must be known and positive on supports")
            corrected[t] = Fraction(profiles[g][t]) / w
        result.append(corrected)
    return result


def decode(taxa, supports, profiles, errors=0, erased=frozenset(), efficiencies=None):
    """Return exact normalized abundances and a checkable path certificate.

    Raises ValueError when a certificate or strict majority is unavailable.
    Success by itself is not evidence that the population/error model holds.
    """
    taxa = tuple(taxa)
    if not taxa or errors < 0:
        raise ValueError("need at least one taxon and a nonnegative error budget")
    corrected = calibrated_values(supports, profiles, efficiencies, erased)
    root = taxa[0]
    recovered, certificates = {}, {}
    for t in taxa:
        paths = marker_paths(taxa, supports, t, root, 2 * errors + 1, erased)
        if paths is None:
            raise ValueError(f"insufficient marker-disjoint paths from {t!r} to {root!r}")
        estimates = []
        for path in paths:
            q = Fraction(1)
            for g, a, b in path:
                q *= corrected[g][a] / corrected[g][b] if corrected[g][b] else Fraction(0)
            estimates.append(q)
        value = next((x for x in estimates if 2 * sum(x == y for y in estimates) > len(estimates)), None)
        if value is None or value <= 0:
            raise ValueError("no positive strict majority; the exact-profile model may fail")
        recovered[t] = value
        certificates[t] = {"paths": paths, "ratios": estimates}
    total = sum(recovered.values())
    return {t: q / total for t, q in recovered.items()}, certificates


def conditional_profiles(supports, weights, efficiencies=None):
    out = []
    for g, support in enumerate(supports):
        vals = {t: Fraction(weights[t]) * Fraction(1 if efficiencies is None else efficiencies[g][t])
                for t in support}
        total = sum(vals.values())
        out.append({t: v / total for t, v in vals.items()} if total else {})
    return out


if __name__ == "__main__":
    from itertools import combinations
    taxa = tuple(range(4))
    supports = list(combinations(taxa, 2))  # K4: min marker cut = 3.
    weights = {0: 1, 1: 2, 2: 3, 3: 5}
    profiles = conditional_profiles(supports, weights)
    profiles[0] = {0: Fraction(99, 100), 1: Fraction(1, 100)}
    answer, certificate = decode(taxa, supports, profiles, errors=1)
    pooled = {t: sum(p.get(t, 0) for p in profiles) / len(profiles) for t in taxa}
    print("Decoded:", {t: str(v) for t, v in answer.items()})
    print("Equal-depth pooled:", {t: str(v) for t, v in pooled.items()})
    print("Marker-disjoint paths per taxon:", {t: len(c["paths"]) for t, c in certificate.items()})
