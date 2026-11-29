#!/usr/bin/env python3
"""Exact, independent finite checks; these are not a substitute for the proof.

Uses integers, Fraction, and actual clade bitsets. No optimization package,
floating-point arithmetic, or Lean compiler is required.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path


def independent(n, edges, mask):
    return all(not (mask >> u & 1 and mask >> v & 1) for u, v in edges)


def alpha(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u

    @lru_cache(None)
    def go(mask):
        if not mask:
            return 0
        v = max((v for v in range(n) if mask >> v & 1),
                key=lambda v: (adj[v] & mask).bit_count())
        return max(go(mask & ~(1 << v)),
                   1 + go(mask & ~(1 << v) & ~adj[v]))
    return go((1 << n) - 1)


def double_subdivision(n, edges, ell):
    q = 2 * ell + 1
    colors = [0] * n
    new_edges = []
    for u, v in edges:
        for direction in (1, -1):
            prev = u
            for position in range(1, q):
                w = len(colors)
                colors.append((direction * position) % q)
                new_edges.append((prev, w))
                prev = w
            new_edges.append((prev, v))
    return len(colors), new_edges, colors


def covers(n, edges, colors, ell):
    q = 2 * ell + 1
    neighbors = [set() for _ in range(n)]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
        assert (colors[u] - colors[v]) % q in (1, q - 1)
    for v in range(n):
        assert {(colors[v] - 1) % q, (colors[v] + 1) % q} <= {
            colors[w] for w in neighbors[v]}
    states = []
    for j in range(q):
        mask = sum(1 << v for v in range(n)
                   if ((colors[v] - j) % q) % 2 == 1)
        assert independent(n, edges, mask)
        assert all(mask >> v & 1 or any(mask >> w & 1 for w in neighbors[v])
                   for v in range(n))
        states.append(mask)
    assert all(sum(mask >> v & 1 for mask in states) == ell for v in range(n))
    return states


def compatible(a, b):
    return a & b == 0 or a & b == a or a & b == b


def taxa_and_clusters(n, edges, k):
    # The exact Lean universe: K+1 dummies, K private leaves per vertex,
    # and ALL ordered pairs. Nonedge markers are ordinary root leaves.
    count = k + 1 + n * k + n * n
    clusters = []
    for v in range(n):
        mask = sum(1 << (k + 1 + v * k + i) for i in range(k))
        for u, w in edges:
            if v in (u, w):
                mask |= 1 << (k + 1 + n * k + u * n + w)
                mask |= 1 << (k + 1 + n * k + w * n + u)
        clusters.append(mask)
    edge_set = {frozenset(e) for e in edges}
    for u, v in combinations(range(n), 2):
        assert compatible(clusters[u], clusters[v]) == (
            frozenset((u, v)) not in edge_set)
    assert all(c.bit_count() >= k for c in clusters)
    return count, clusters


def singleton_bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def coarse_nodes(taxon_count, clusters, state):
    active = [clusters[v] for v in range(len(clusters)) if state >> v & 1]
    union = 0
    for c in active:
        assert c & union == 0
        union |= c
    # Taxon 0 is the outgroup; exclude it before rooting the tree.
    root_leaves = ((1 << taxon_count) - 1) & ~union & ~1
    root = active + list(singleton_bits(root_leaves))
    nodes = [list(singleton_bits(c)) for c in active] + [root]
    return active, nodes


def binary_clades(active, nodes, sample_index):
    result = set(active)
    for children in nodes:
        k = len(children)
        shift = sample_index % k
        order = children[shift:] + children[:shift]
        prefix = order[0]
        # Left-associated caterpillar, with the full node clade omitted here.
        for child in order[1:-1]:
            prefix |= child
            result.add(prefix)
    return result


def check_binary_posterior(n, edges, ell, a, k):
    h_n, h_edges, colors = double_subdivision(n, edges, ell)
    states = covers(h_n, h_edges, colors, ell)
    taxa, clusters = taxa_and_clusters(h_n, h_edges, k)
    coarse = [coarse_nodes(taxa, clusters, s) for s in states]
    m = max(len(children) for _, nodes in coarse for children in nodes)
    assert min(len(children) for _, nodes in coarse for children in nodes) >= k
    q = 2 * ell + 1
    counts = Counter()
    direct_losses = [Fraction(0) for _ in range(3)]
    test_reports = [set(), {clusters[0]}, {clusters[v] for v in range(h_n)
                                         if states[0] >> v & 1}]
    for state, (active, nodes) in zip(states, coarse):
        for r in range(m):
            clades = binary_clades(active, nodes, r)
            assert len(clades) == taxa - 3
            assert all(2 <= c.bit_count() <= taxa - 2 and not (c & 1)
                       for c in clades)
            assert all((c in clades) == bool(state >> v & 1)
                       for v, c in enumerate(clusters))
            # All prefix chains at each coarse node are nested; the construction
            # is binary. Check full laminarity at representative shifts as well.
            if r in (0, m - 1):
                assert all(compatible(c, d) for c, d in combinations(clades, 2))
            counts.update(clades)
            for i, report in enumerate(test_reports):
                direct_losses[i] += a * len(report - clades) + (1 - a) * len(clades - report)
    samples = q * m
    candidates = set(clusters)
    assert all(counts[c] == ell * m for c in candidates)
    extra_max = max((c for s, c in counts.items() if s not in candidates), default=0)
    assert Fraction(extra_max, samples) <= Fraction(2, k) < a
    p = Fraction(ell, q)
    assert a < p
    baseline = (1 - a) * (taxa - 3)
    for report, total in zip(test_reports, direct_losses):
        assert total / samples == baseline - (p - a) * len(report)
    return {"original_vertices": n, "original_edges": len(edges), "ell": ell,
            "alpha": str(a), "K": k, "subdivision_vertices": h_n,
            "taxa": taxa, "posterior_samples": samples,
            "candidate_support": str(p), "maximum_extra_support": str(Fraction(extra_max, samples)),
            "distinct_observed_splits": len(counts)}


def main():
    path_cases = 0
    for ell in range(1, 7):
        for left, right in product((0, 1), repeat=2):
            best = -1
            for interior in product((0, 1), repeat=2 * ell):
                sequence = (left,) + interior + (right,)
                if all(not (u and v) for u, v in zip(sequence, sequence[1:])):
                    best = max(best, sum(interior))
            assert best == ell - left * right
            path_cases += 1

    graph_cases = 0
    for n in range(2, 5):
        possible = list(combinations(range(n), 2))
        for mask in range(1 << len(possible)):
            edges = [e for i, e in enumerate(possible) if mask >> i & 1]
            if set(sum(([u, v] for u, v in edges), [])) != set(range(n)):
                continue
            for ell in (1, 2):
                h_n, h_edges, colors = double_subdivision(n, edges, ell)
                covers(h_n, h_edges, colors, ell)
                best = max(2 * ell * len(edges) + s.bit_count() -
                           2 * sum(bool(s >> u & 1 and s >> v & 1) for u, v in edges)
                           for s in range(1 << n))
                assert best == 2 * ell * len(edges) + alpha(n, edges)
                assert alpha(h_n, h_edges) == best
                graph_cases += 1

    arc_cases = 0
    for k in range(2, 25):
        for length in range(1, k):
            arcs = [frozenset((j + i) % k for i in range(length)) for j in range(k)]
            assert len(set(arcs)) == k
            for m in (k, k + 1, 2 * k - 1, 2 * k + 3):
                counts = Counter(arcs[j % k] for j in range(m))
                assert max(counts.values()) <= (m + k - 1) // k
                assert Fraction(max(counts.values()), m) <= Fraction(2, k)
                arc_cases += 1

    constant_cases = 0
    for b in range(3, 100):
        for a in range(1, (b + 1) // 2):
            assert Fraction(2, 2 * b + 1) < Fraction(a, b) < Fraction(b, 2 * b + 1)
            constant_cases += 1

    posterior_cases = [
        check_binary_posterior(2, [(0, 1)], 1, Fraction(1, 4), 9),
        check_binary_posterior(3, [(0, 1), (1, 2)], 1, Fraction(1, 4), 9),
        check_binary_posterior(3, [(0, 1), (1, 2), (0, 2)], 1, Fraction(1, 4), 9),
        check_binary_posterior(2, [(0, 1)], 2, Fraction(1, 3), 7),
    ]
    output = {"arithmetic": "exact integers and rational numbers", "path_endpoint_cases": path_cases,
              "exhaustive_graph_gadgets": graph_cases, "cyclic_refinement_cases": arc_cases,
              "fixed_threshold_constant_cases": constant_cases, "binary_posteriors": posterior_cases,
              "status": "all checks passed"}
    path = Path(__file__).with_name("results.json")
    path.write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
