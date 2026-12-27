#!/usr/bin/env python3
"""Build an ordinary leaf-metric MST from a Yushmanov distance encoding."""

from fractions import Fraction
import argparse
import json
from pathlib import Path


def reconstruct(order, anchor_distances, consecutive_distances):
    """Reconstruct an additive encoding. Input order and entries are assumed valid."""
    n = len(order)
    if n < 3 or set(order) != set(range(n)):
        raise ValueError("order must be a permutation of at least three labels 0 through n-1")
    if len(anchor_distances) != n - 1 or len(consecutive_distances) != n - 2:
        raise ValueError("provide n-1 anchor distances and n-2 consecutive nonanchor distances")

    anchor, current = order[:2]
    depth = anchor_distances[0]
    spine = [(anchor, 0), (current, depth)]
    tree = [dict() for _ in order]
    tree[anchor][current] = tree[current][anchor] = depth
    for following, height, step in zip(order[2:], anchor_distances[1:], consecutive_distances):
        shared = Fraction(depth + height - step, 2)
        if not 0 <= shared <= min(depth, height):
            raise ValueError("the distances violate an anchor triangle")
        # Discard only the end of the old spine. All tree edges are retained.
        while spine[-2][1] > shared:
            spine.pop()
        a, a_depth = spine[-2]
        b, b_depth = spine[-1]
        node = len(tree)
        del tree[a][b]
        del tree[b][a]
        tree.append({a: shared - a_depth, b: b_depth - shared, following: height - shared})
        tree[a][node] = shared - a_depth
        tree[b][node] = b_depth - shared
        tree[following][node] = height - shared
        spine[-1] = (node, shared)
        spine.append((following, height))
        depth = height
    return tree


def nearest_regions(tree, n):
    """Nearest-leaf distance and tie-broken representative at every tree vertex."""
    parent = [-1] * len(tree)
    order = [0]
    for node in order:
        for child in tree[node]:
            if child != parent[node]:
                parent[child] = node
                order.append(child)

    sentinel = (float("inf"), n, -1)
    best_below = [(sentinel, sentinel)] * len(tree)
    for node in reversed(order):
        first = (0, node, -1) if node < n else sentinel
        second = sentinel
        for child, length in tree[node].items():
            if child == parent[node]:
                continue
            distance, label, _ = best_below[child][0]
            candidate = (distance + length, label, child)
            if candidate < first:
                first, second = candidate, first
            elif candidate < second:
                second = candidate
        best_below[node] = (first, second)

    outside = [sentinel[:2]] * len(tree)
    nearest = [None] * len(tree)
    for node in order:
        first, second = best_below[node]
        nearest[node] = min(first[:2], outside[node])
        for child, length in tree[node].items():
            if child == parent[node]:
                continue
            usable = second if first[2] == child else first
            distance, label = min(usable[:2], outside[node])
            outside[child] = (distance + length, label)
    return nearest


def leaf_metric_mst(tree, n):
    nearest = nearest_regions(tree, n)
    edges = []
    for i, neighbors in enumerate(tree):
        a_distance, a = nearest[i]
        for j, weight in neighbors.items():
            if i < j:
                b_distance, b = nearest[j]
                if a != b:
                    edges.append((*sorted((a, b)), a_distance + weight + b_distance))
    if len(edges) != n - 1:
        raise ValueError("distinct leaves must have positive distance")
    return edges


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("encoding", type=Path)
    args = parser.parse_args()
    data = json.loads(args.encoding.read_text(), parse_float=Fraction)
    order = data["order"]
    anchor = list(map(Fraction, data["anchor_distances"]))
    path = list(map(Fraction, data["consecutive_nonanchor_distances"]))
    edges = leaf_metric_mst(reconstruct(order, anchor, path), len(order))
    print(json.dumps({"edges": [(u, v, str(weight)) for u, v, weight in edges]}, indent=2))


if __name__ == "__main__":
    main()
