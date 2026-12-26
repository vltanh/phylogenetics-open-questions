#!/usr/bin/env python3
"""Independent graph/root enumeration; this does not invoke Lean."""
from __future__ import annotations
import itertools
import random
import sys
from functools import lru_cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "prototype"))
from nni import Species, all_corrections, apply_candidate, unroot


@lru_cache(None)
def trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    answer = []
    for bits in range(1 << (len(labels) - 1)):
        left = (labels[0],) + tuple(labels[i + 1] for i in range(len(labels) - 1)
                                   if bits & (1 << i))
        right = tuple(x for x in labels if x not in left)
        if not right:
            continue
        answer.extend((a, b) for a in trees(left) for b in trees(right))
    return tuple(answer)


def unrooted_signature(adj, labels):
    whole = frozenset(labels.values())
    splits = []
    for u in adj:
        for v in adj[u]:
            if u >= v:
                continue
            stack = [u]
            seen = {v}
            side = set()
            while stack:
                x = stack.pop()
                if x in seen:
                    continue
                seen.add(x)
                if x in labels:
                    side.add(labels[x])
                stack.extend(adj[x])
            other = whole - side
            if len(side) > 1 and len(other) > 1:
                splits.append(min(tuple(sorted(side)), tuple(sorted(other))))
    return tuple(sorted(splits))


def all_unrooted(labels):
    unique = {}
    for t in trees(labels):
        adj, leaf_labels = unroot(t)
        unique.setdefault(unrooted_signature(adj, leaf_labels), t)
    return list(unique.values())


def brute_root_score(species, adj, labels, edge):
    """LCA by ancestor climbing; count gene lineages on literal species edges."""
    def lca(a, b):
        while species.depth[a] > species.depth[b]:
            a = species.parent[a]
        while species.depth[b] > species.depth[a]:
            b = species.parent[b]
        while a != b:
            a, b = species.parent[a], species.parent[b]
        return a

    x, y = edge
    parent = {x: -1, y: -1}
    order = [x, y]
    for u in order:
        for v in adj[u]:
            if {u, v} == {x, y} or v == parent[u]:
                continue
            parent[v] = u
            order.append(v)
    images = {}
    counts = {}

    def add_path(a, b):
        c = lca(a, b)
        for z in (a, b):
            while z != c:
                counts[z] = counts.get(z, 0) + 1
                z = species.parent[z]
        return c

    for u in reversed(order):
        if u in labels:
            images[u] = species.label_node[labels[u]]
        else:
            children = [v for v in adj[u] if parent.get(v) == u]
            a, b = children
            images[u] = add_path(images[a], images[b])
    add_path(images[x], images[y])
    raw = sum(counts.values())
    extra = sum(c - 1 for c in counts.values())
    return raw, extra, frozenset(counts)


COUNTS = {"tree_pairs": 0, "neighbor_optima": 0, "root_scores": 0,
          "directional_minima": 0, "normalization_checks": 0,
          "query_count_checks": 0}


def verify(species_tree, gene_tree, weak=None, penalties=None):
    species = Species(species_tree)
    adj, labels = unroot(gene_tree)
    before = species.queries
    candidates, original_scores, minima = all_corrections(species, adj, labels,
                                                         weak, penalties)
    n = len(labels)
    assert species.queries - before == 5 * n - 9 + 7 * (len(candidates) - 1)
    COUNTS["query_count_checks"] += 1
    original_brute = {e: brute_root_score(species, adj, labels, e)[0]
                      for e in original_scores}
    assert original_scores == original_brute
    expected_support = None
    for candidate in candidates:
        corrected = apply_candidate(adj, candidate)
        roots = [(u, v) for u in corrected for v in corrected[u] if u < v]
        scores = []
        for e in roots:
            raw, extra, support = brute_root_score(species, corrected, labels, e)
            if expected_support is None:
                expected_support = support
            assert support == expected_support
            assert raw - len(support) == extra
            assert species.sample_offset(labels.values()) == len(support)
            COUNTS["normalization_checks"] += 1
            COUNTS["root_scores"] += 1
            scores.append(raw)
        assert candidate.raw_score == min(scores)
        assert candidate.root_edge in roots
        assert brute_root_score(species, corrected, labels, candidate.root_edge)[0] == min(scores)
        COUNTS["neighbor_optima"] += 1
    for (u, v), (claimed, witness) in minima.items():
        stack = [u]
        seen = {v}
        edges = {tuple(sorted((u, v)))}
        while stack:
            w = stack.pop()
            if w in seen:
                continue
            seen.add(w)
            for z in adj[w]:
                if z not in seen:
                    edges.add(tuple(sorted((w, z))))
                    stack.append(z)
        assert claimed == min(original_brute[e] for e in edges)
        assert witness in edges and original_brute[witness] == claimed
        COUNTS["directional_minima"] += 1
    COUNTS["tree_pairs"] += 1


def random_tree(labels, rng):
    pool = list(labels)
    while len(pool) > 1:
        a = pool.pop(rng.randrange(len(pool)))
        b = pool.pop(rng.randrange(len(pool)))
        pool.append((a, b))
    return pool[0]


def main():
    for n in range(2, 6):
        labels = tuple(map(str, range(n)))
        for s, g in itertools.product(trees(labels), all_unrooted(labels)):
            verify(s, g)
    rng = random.Random(712051)
    for n in range(4, 25):
        labels = list(map(str, range(n)))
        # Different sizes, missing species, and repeated species labels.
        for _ in range(4):
            s = random_tree(labels, rng)
            sampled = [rng.choice(labels[:max(2, n - 2)]) for _ in range(n + 3)]
            g = random_tree(sampled, rng)
            verify(s, g)
            adj, leaf = unroot(g)
            internal = [frozenset((u, v)) for u in adj for v in adj[u]
                        if u < v and u not in leaf and v not in leaf]
            weak = set(rng.sample(internal, len(internal) // 2))
            verify(s, g, weak, {e: rng.randrange(8) for e in weak})
    print(COUNTS)


if __name__ == "__main__":
    main()
