#!/usr/bin/env python3
"""Choose a baseline or legal nonanchor-cycle cut for Algorithm 4."""

import argparse
from fractions import Fraction
from itertools import accumulate
import json
from math import inf
from pathlib import Path


def greedy_walk(d, anchor, seed):
    """Return the backward nonanchor order with lower-index tie priority."""
    unvisited = set(range(len(d))) - {anchor, seed}
    walk = [seed]
    while unvisited:
        current = walk[-1]
        following = max(unvisited, key=lambda i: (d[anchor][i] - d[current][i], -i))
        unvisited.remove(following)
        walk.append(following)
    return walk


def add_circular_interval(delta, start, end, value):
    """Add to an interval of indices of length less than the cycle, before summing."""
    size = len(delta) - 1
    stop = start % size + (end - start)
    start %= size
    delta[start] += value
    if stop <= size:
        delta[stop] -= value
    else:
        delta[size] -= value
        delta[0] += value
        delta[stop - size] -= value


def legal_cuts(d, anchor, cycle):
    reject = [0] * (len(cycle) + 1)
    for i, current in enumerate(cycle):
        def priority(other):
            return d[anchor][other] - d[current][other], -other

        successor = cycle[(i + 1) % len(cycle)]
        current_choice = priority(successor)
        for q in range(2, len(cycle)):
            if priority(cycle[(i + q) % len(cycle)]) > current_choice:
                add_circular_interval(reject, i + q, i + len(cycle), 1)
                break
    return [failures == 0 for failures in list(accumulate(reject))[:-1]]


def unclipped_cut_scores(d, anchor, cycle):
    """All legal cut SSEs with no failed anchor triangles on the retained path."""
    size = len(cycle)
    heights = d[anchor]

    def shared_twice(a, b):
        return heights[a] + heights[b] - d[a][b]

    weights = [shared_twice(x, cycle[(i + 1) % size]) for i, x in enumerate(cycle)]
    bad_edges = [
        not 0 <= weights[i] <= 2 * min(heights[x], heights[cycle[(i + 1) % size]])
        for i, x in enumerate(cycle)
    ]
    bad_count = sum(bad_edges)
    feasible = [
        legal and bad_count == bad_edges[cut]
        for cut, legal in enumerate(legal_cuts(d, anchor, cycle))
    ]
    if not any(feasible):
        return {}

    suffix_min = list(reversed(list(accumulate(reversed(weights), min))))
    delta = [0] * (size + 1)
    prefix_min = inf
    for i, x in enumerate(cycle[:-1]):
        forward_min = inf
        for j in range(i + 1, size):
            forward_min = min(forward_min, weights[j - 1])
            reverse_min = min(prefix_min, suffix_min[j])
            observed = shared_twice(x, cycle[j])
            add_circular_interval(delta, i, j, (observed - reverse_min) ** 2)
            add_circular_interval(delta, j, i + size, (observed - forward_min) ** 2)
        prefix_min = min(prefix_min, weights[i])
    return {
        cut: sse for cut, sse in enumerate(list(accumulate(delta))[:-1]) if feasible[cut]
    }


def fit_algorithm4(d, anchor, backward):
    """Apply the original clipped two-point least-squares insertions exactly."""
    size = len(d)
    tree = [dict() for _ in range(size)]
    half = Fraction(1, 2)
    forward = reversed(backward)
    current = next(forward)
    length = d[anchor][current]
    tree[anchor][current] = tree[current][anchor] = length
    spine = [(anchor, 0), (current, length)]
    for following in forward:
        along = half * (length + d[anchor][following] - d[current][following])
        along = max(0, min(along, length))
        pendant = half * (d[anchor][following] + d[current][following] - length)
        pendant = max(0, pendant)
        # Splitting even at a vertex keeps old labels as leaves with zero edges.
        edge = next(i for i in range(1, len(spine)) if spine[i][1] >= along)
        a, a_depth = spine[edge - 1]
        b, b_depth = spine[edge]
        vertex = len(tree)
        del tree[a][b]
        del tree[b][a]
        tree.append({a: along - a_depth, b: b_depth - along, following: pendant})
        tree[a][vertex] = along - a_depth
        tree[b][vertex] = b_depth - along
        tree[following][vertex] = pendant
        length = along + pendant
        spine = spine[:edge] + [(vertex, along), (following, length)]
        current = following
    return tree


def tree_sse(d, tree):
    score = 0
    for start in range(len(d)):
        stack = [(start, -1, 0)]
        while stack:
            node, prior, distance = stack.pop()
            if start < node < len(d):
                score += (distance - d[start][node]) ** 2
            stack.extend(
                (other, node, distance + weight)
                for other, weight in tree[node].items()
                if other != prior
            )
    return score


def choose_pair(d, anchor, baseline_seed):
    baseline = greedy_walk(d, anchor, baseline_seed)
    tree = fit_algorithm4(d, anchor, baseline)
    best_sse, best_order = tree_sse(d, tree), baseline
    for cycle in (baseline, baseline[::-1]):
        candidates = unclipped_cut_scores(d, anchor, cycle)
        if candidates:
            cut = min(candidates, key=candidates.__getitem__)
            if candidates[cut] < best_sse:
                best_sse = candidates[cut]
                best_order = cycle[cut + 1:] + cycle[:cut + 1]
    if best_order != baseline:
        tree = fit_algorithm4(d, anchor, best_order)
    return best_order, best_sse, tree


def read_matrix(path):
    rows = json.loads(path.read_text(), parse_float=Fraction)
    d = [[Fraction(x) for x in row] for row in rows]
    size = len(d)
    if size < 3 or any(len(row) != size for row in d):
        raise ValueError("provide a square matrix with at least three labels")
    for i, row in enumerate(d):
        if row[i] != 0 or any(x < 0 or x != d[j][i] for j, x in enumerate(row)):
            raise ValueError("entries must be symmetric and nonnegative with zero diagonal")
    return d


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("matrix", type=Path)
    parser.add_argument("--anchor", type=int)
    parser.add_argument("--seed", type=int)
    args = parser.parse_args()
    d = read_matrix(args.matrix)
    anchor, seed = args.anchor, args.seed
    if anchor is None and seed is None:
        pairs = ((i, j) for i in range(len(d)) for j in range(i + 1, len(d)))
        anchor, seed = max(pairs, key=lambda p: d[p[0]][p[1]])
    elif anchor is None or seed is None or anchor == seed or not (
        0 <= anchor < len(d) and 0 <= seed < len(d)
    ):
        parser.error("pass both --anchor and --seed as distinct valid matrix indices")
    order, sse, tree = choose_pair(d, anchor, seed)
    print(json.dumps({
        "anchor": anchor,
        "baseline_seed": seed,
        "selected_seed": order[0],
        "order": [anchor, *reversed(order)],
        "sum_squared_residuals": str(sse),
        "tree_edges": [
            (i, j, str(weight))
            for i, neighbors in enumerate(tree)
            for j, weight in neighbors.items()
            if i < j
        ],
    }, indent=2))


if __name__ == "__main__":
    main()
