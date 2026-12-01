#!/usr/bin/env python3
"""Independent exact checks of the concrete binary posterior construction.

Builds literal rooted binary trees (with a fixed outgroup), extracts their
unrooted splits, and computes empirical marginals. No Lean compilation.
"""
from collections import Counter
from fractions import Fraction as Q


def doubled_subdivision(n, edges, ell):
    colors = [0] * n
    out = []
    for u, v in edges:
        for a, b in [(u, v), (v, u)]:
            path = [a]
            for color in range(1, 2 * ell + 1):
                path.append(len(colors))
                colors.append(color)
            path.append(b)
            out.extend(zip(path, path[1:]))
    return colors, {tuple(sorted(e)) for e in out}


def maximum_independent(n, edges):
    edge_masks = [(1 << u) | (1 << v) for u, v in edges]
    return max(s.bit_count() for s in range(1 << n)
               if all(s & e != e for e in edge_masks))


def caterpillar(children, rotation):
    k = len(children)
    ordered = children[rotation % k:] + children[:rotation % k]
    out = ordered[0]
    for child in ordered[1:]:
        out = (out, child)
    return out


def literal_splits(tree, taxa):
    stack = [(tree, False)]
    masks = []
    splits = set()
    full = (1 << taxa) - 1
    while stack:
        node, done = stack.pop()
        if isinstance(node, int):
            masks.append(1 << node)
        elif not done:
            stack.extend([(node, True), (node[1], False), (node[0], False)])
        else:
            b, a = masks.pop(), masks.pop()
            assert not a & b, "A taxon appeared twice in a binary tree"
            mask = a | b
            masks.append(mask)
            canonical = (full ^ mask) if mask & 1 else mask
            if 1 < canonical.bit_count() < taxa - 1:
                splits.add(canonical)
    assert masks == [full]
    assert len(splits) == taxa - 3
    return splits


def witness(n, edges, ell, K, alpha):
    assert 0 < alpha < Q(ell, 2 * ell + 1)
    assert Q(2, K) < alpha
    assert all(any(v in e for e in edges) for v in range(n))
    colors, hedges = doubled_subdivision(n, edges, ell)
    N, r = len(colors), 2 * ell + 1
    assert maximum_independent(N, hedges) == (
        2 * ell * len(edges) + maximum_independent(n, edges))
    adjacent = {v: set() for v in range(N)}
    for u, v in hedges:
        adjacent[u].add(v)
        adjacent[v].add(u)
        assert (colors[u] - colors[v]) % r in (1, r - 1)
    # This is exactly Fin (K+1) + (V*Fin K + V*V), including unused markers.
    # Dummy 0 is the outgroup; the root retains K ordinary dummy leaves.
    private0 = K + 1
    taxa = private0 + N * K + N * N
    marker0 = private0 + N * K
    clusters = []
    for v in range(N):
        leaves = set(range(private0 + v * K, private0 + (v + 1) * K))
        for u in adjacent[v]:
            leaves.add(marker0 + v * N + u)
            leaves.add(marker0 + u * N + v)
        clusters.append(leaves)
    masks = [sum(1 << t for t in A) for A in clusters]
    for u in range(N):
        for v in range(u + 1, N):
            crossing = bool(masks[u] & masks[v]) and bool(masks[u] & ~masks[v]) \
                and bool(masks[v] & ~masks[u])
            assert crossing == (v in adjacent[u])
    states, arities = [], []
    for j in range(r):
        cycle_set = {(j + 2 * s) % r for s in range(ell)}
        chosen = [v for v in range(N) if colors[v] in cycle_set]
        chosen_set = set(chosen)
        assert all(v not in adjacent[u] for u in chosen for v in chosen)
        assert all(v in chosen_set or adjacent[v] & chosen_set for v in range(N))
        used = set().union(*(clusters[v] for v in chosen))
        loose = [t for t in range(1, taxa) if t not in used]
        arities.extend([len(clusters[v]) for v in chosen])
        arities.append(len(chosen) + len(loose))
        states.append((chosen, loose))
    assert min(arities) >= K
    M = max(arities)
    counts = Counter()
    for chosen, loose in states:
        for j in range(M):
            children = [caterpillar(sorted(clusters[v]), j) for v in chosen] + loose
            tree = (0, caterpillar(children, j))
            splits = literal_splits(tree, taxa)
            assert all((masks[v] in splits) == (v in chosen) for v in range(N))
            counts.update(splits)
    samples = r * M
    candidate_set = set(masks)
    assert all(counts[A] == ell * M for A in masks)
    extra = max((Q(c, samples) for A, c in counts.items() if A not in candidate_set),
                default=Q(0))
    assert extra <= Q(2, K) < alpha
    positive = {A for A, c in counts.items() if Q(c, samples) > alpha}
    assert positive == candidate_set
    return dict(original_vertices=n, subdivision_vertices=N, taxa=taxa,
                binary_samples=samples, candidate_marginal=str(Q(ell, r)),
                largest_extra_marginal=str(extra), alpha=str(alpha))


def arc_checks():
    checks = 0
    for k in range(2, 18):
        for length in range(1, k):
            arcs = [frozenset((start + t) % k for t in range(length))
                    for start in range(k)]
            assert len(set(arcs)) == k
            for M in (k, k + 1, 2 * k - 1, 3 * k + 2):
                counts = Counter(arcs[j % k] for j in range(M))
                assert max(counts.values()) <= M // k + 1
                assert Q(max(counts.values()), M) <= Q(2, k)
                checks += 1
    return checks


if __name__ == '__main__':
    import json
    cases = [witness(2, [(0, 1)], 1, 9, Q(1, 4)),
             witness(3, [(0, 1), (1, 2), (0, 2)], 1, 9, Q(1, 4)),
             witness(2, [(0, 1)], 3, 6, Q(2, 5))]
    print(json.dumps({'status': 'passed', 'arc_checks': arc_checks(),
                      'literal_binary_posterior_checks': cases,
                      'lean_compiled': False}, indent=2))
