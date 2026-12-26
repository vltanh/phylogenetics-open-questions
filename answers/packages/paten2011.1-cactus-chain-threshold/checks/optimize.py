"""Exact chain-threshold refinement for short, forward collinear rows."""

import argparse
from itertools import chain, combinations
import json
from pathlib import Path

import networkx as nx


def read_rows(raw_rows, alpha):
    """Column IDs increase in the shared order. Each row uses an ID once."""
    if type(alpha) is not int or alpha < 1:
        raise ValueError("alpha must be a positive integer")
    rows = []
    for row in raw_rows:
        if (any(type(column) is not int or column < 0 for column in row)
                or sorted(set(row)) != row or len(row) >= 2 * alpha):
            raise ValueError("rows must be strictly increasing with fewer than 2*alpha columns")
        rows.append(frozenset(row))
    if len(rows) < 2:
        raise ValueError("at least two rows are required")
    return rows


def common(rows, group):
    first, *remaining = (rows[index] for index in group)
    return first.intersection(*remaining)


def matching_instance(rows, alpha):
    n = len(rows)
    real = range(n)
    dummy = range(n, 2 * n)
    reserve = range(2 * n, 2 * n + 4)
    max_length = max(map(len, rows))
    vertices = frozenset(range(2 * n + 4))
    pairs, triples = {}, {}
    for u in real:
        for v in range(u + 1, n):
            uv = rows[u] & rows[v]
            if len(uv) >= alpha:
                pairs[u, v] = 2 * (max_length - len(uv))
                for w in range(v + 1, n):
                    uvw = uv & rows[w]
                    if len(uvw) >= alpha:
                        triples[u, v, w] = 3 * (max_length - len(uvw))
    pairs.update({(row, partner): 2 * max_length for row in real for partner in dummy})
    pairs.update({pair: 2 * max_length for pair in combinations(range(n, 2 * n + 4), 2)})
    triples[tuple(list(reserve)[:3])] = 3 * max_length
    initial = {(row, n + row) for row in real} | {(2 * n, 2 * n + 1), (2 * n + 2, 2 * n + 3)}
    return vertices, pairs, triples, initial


def minimum_simplex(vertices, pairs, triples, initial):
    """Anshelevich--Karagiozova augmentation using exact graph matchings."""
    graph = nx.Graph()
    graph.add_nodes_from(sorted(vertices))
    graph.add_weighted_edges_from((u, v, cost) for (u, v), cost in pairs.items())
    current_cost = sum(pairs[edge] for edge in initial)
    current_pairs, current_triples = initial, set()
    while True:
        best_cost = current_cost
        completions = {}
        # The parity of the number of chosen triples equals that of |vertices|.
        # An improving augmentor therefore changes either zero or two triples.
        for changes in chain(((),), combinations(triples, 2)):
            kept = current_triples.symmetric_difference(changes)
            used = frozenset(node for edge in kept for node in edge)
            if len(used) != 3 * len(kept):
                continue
            if used not in completions:
                matching = nx.min_weight_matching(graph.subgraph(vertices - used))
                matching = {tuple(sorted(pair)) for pair in matching}
                if 2 * len(matching) + len(used) == len(vertices):
                    completions[used] = sum(pairs[edge] for edge in matching), matching
                else:
                    completions[used] = None
            completion = completions[used]
            if completion is not None:
                pair_cost, matching = completion
                cost = pair_cost + sum(triples[edge] for edge in kept)
                if cost < best_cost:
                    best_cost = cost
                    best_pairs, best_triples = matching, kept
        if best_cost == current_cost:
            return current_pairs | current_triples
        current_cost = best_cost
        current_pairs, current_triples = best_pairs, best_triples


def optimal_groups(rows, alpha, strict=False):
    n = len(rows)
    if strict:
        total = common(rows, range(n))
        return [tuple(range(n))] if len(total) >= alpha else None
    vertices, pairs, triples, initial = matching_instance(rows, alpha)
    collapse = minimum_simplex(vertices, pairs, triples, initial)
    return sorted(group for group in collapse if max(group) < n)


def retained_columns(rows, groups):
    return [(column, group) for group in groups for column in sorted(common(rows, group))]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path, help="JSON with rows of sorted column IDs and alpha")
    parser.add_argument("--include-empty-cycles", action="store_true",
                        help="also apply the length threshold to cycles carrying only stubs")
    args = parser.parse_args()
    instance = json.loads(args.instance.read_text())
    alpha = instance["alpha"]
    rows = read_rows(instance["rows"], alpha)
    groups = optimal_groups(rows, alpha, args.include_empty_cycles)
    if groups is None:
        print("null")
    else:
        retained = retained_columns(rows, groups)
        print(json.dumps({"weight": sum(len(group) for _, group in retained),
                          "columns": retained}, indent=2))


if __name__ == "__main__":
    main()
