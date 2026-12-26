#!/usr/bin/env python3
"""Recompute pendant quotients with edge-grown unrooted graphs and distances."""
from collections import deque
from functools import lru_cache
from itertools import combinations, product
import json

from verify import sample
from modules import minimum, restricted_value


def graphs(n):
    result = [{-1: {0, 1, 2}, 0: {-1}, 1: {-1}, 2: {-1}}]
    for leaf in range(3, n):
        following = []
        for graph in result:
            for a, b in [(a, b) for a in graph for b in graph[a] if a < b]:
                fresh = {v: set(neighbors) for v, neighbors in graph.items()}
                vertex = min(fresh) - 1
                fresh[a].remove(b)
                fresh[b].remove(a)
                fresh[a].add(vertex)
                fresh[b].add(vertex)
                fresh[vertex] = {a, b, leaf}
                fresh[leaf] = {vertex}
                following.append(fresh)
        result = following
    return result


@lru_cache(None)
def rows(labels):
    n = len(labels)
    if n < 4:
        return ((),)
    result = []
    signatures = set()
    for graph in graphs(n):
        distances = {}
        for a in range(n):
            queue = deque([(a, 0)])
            seen = {a}
            while queue:
                v, depth = queue.popleft()
                distances[a, v] = depth
                for w in graph[v] - seen:
                    seen.add(w)
                    queue.append((w, depth + 1))
        signature = tuple(distances[a, b] for a, b in combinations(range(n), 2))
        assert signature not in signatures
        signatures.add(signature)
        row = []
        for a, b, c, d in combinations(range(n), 4):
            pairs = [(a, b), (a, c), (a, d)]
            sums = [distances[a, b] + distances[c, d],
                    distances[a, c] + distances[b, d],
                    distances[a, d] + distances[b, c]]
            assert sums.count(min(sums)) == 1
            side = {labels[i] for i in pairs[sums.index(min(sums))]}
            q = tuple(labels[i] for i in [a, b, c, d])
            row.append((q, min(tuple(sorted(side)), tuple(sorted(set(q) - side)))))
        result.append(tuple(row))
    expected = 1
    for count in range(3, n):
        expected *= 2 * count - 3
    assert len(result) == expected
    return tuple(result)


def canonical(q, side):
    return min(tuple(sorted(side)), tuple(sorted(set(q) - set(side))))


def graph_optimum(labels, data, weights=None):
    values = []
    for row in rows(tuple(sorted(labels))):
        values.append(sum((weights.get(q, 1) if weights else 1)
                          for q, split in row if canonical(q, data[q]) != split))
    return min(values)


def main():
    triples = list(combinations(range(4), 3))
    compression = 0
    deletion = 0
    sharp = []
    for partners in product(*triples):
        table = dict(zip(triples, partners))
        for size in [2, 3]:
            V, M, data = sample(size, table)
            full = graph_optimum(V, data)
            first = min(M)
            reps = V - M | {first}
            weights = {q: size if first in q else 1 for q in combinations(sorted(reps), 4)}
            weighted = graph_optimum(reps, data, weights)
            assert full == weighted == restricted_value(M, V, data)
            compression += 1
            for K in [1, 2, 3]:
                for kept in combinations(sorted(M), min(K, size)):
                    W = V - M | set(kept)
                    assert min(K, full) == min(K, graph_optimum(W, data))
                    deletion += 1
            if partners == (0, 0, 2, 1):
                assert full == size
                assert full == minimum(V, data)
                for x in M:
                    assert graph_optimum(V - {x}, data) == size - 1
                sharp.append({"group_size": size, "optimum": full,
                              "all_single_deletions": size})
    # Distance-derived finite private certificate over every unrooted five-tree.
    _, _, data = sample(1, dict(zip(triples, (0, 0, 2, 1))))
    private_errors = [sum(canonical(q, data[q]) != split for q, split in row if 4 in q)
                      for row in rows(tuple(range(5)))]
    assert min(private_errors) == 1 and len(private_errors) == 15
    assert len(rows(tuple(range(7)))) == 945
    print(json.dumps({"status": "PASS", "unrooted_graphs_on_seven_taxa": 945,
                      "quartet_distance_checks_on_seven_taxa": 945 * 35,
                      "all_private_partner_words": 81,
                      "exact_weighted_quotient_comparisons": compression,
                      "every_kept_subset_capped_comparisons": deletion,
                      "private_five_tree_errors": sorted(private_errors),
                      "sharp_families": sharp}, indent=2))


if __name__ == "__main__":
    main()
