"""Exact Jukes–Cantor edge-information envelopes and prior calibration."""

import argparse
from fractions import Fraction as F
from functools import lru_cache
import json
from math import expm1, log, log1p, prod, sqrt
from pathlib import Path


@lru_cache(maxsize=None)
def pattern_classes(leaves):
    """One representative per permutation orbit of the four states."""
    def visit(prefix, maximum):
        if len(prefix) == leaves:
            return [(prefix, prod(range(4 - maximum, 5)))]
        result = []
        for symbol in range(min(maximum + 1, 3) + 1):
            result.extend(visit(prefix + (symbol,), max(maximum, symbol)))
        return result

    return tuple(visit((0,), 0))


def pattern_probability(edges, fidelities, leaves, pattern):
    graph = {}
    for (a, b), u in zip(edges, fidelities):
        graph.setdefault(a, []).append((b, u))
        graph.setdefault(b, []).append((a, u))

    def collect(node, parent):
        if node < leaves:
            return [F(k == pattern[node]) for k in range(4)]
        probabilities = [F(1)] * 4
        for child, u in graph[node]:
            if child == parent:
                continue
            p = collect(child, node)
            base = (1 - u) * sum(p) / 4
            probabilities = [value * (base + u * other)
                             for value, other in zip(probabilities, p)]
        return probabilities
    return sum(collect(leaves, None)) / 4


def information(edges, fidelities, leaves, selected):
    """Fisher information per site for the selected edge length."""
    edges = tuple(edges)
    fidelities = tuple(map(F, fidelities))
    u = fidelities[selected]
    left = fidelities[:selected] + (F(0),) + fidelities[selected + 1:]
    right = fidelities[:selected] + (F(1),) + fidelities[selected + 1:]
    answer = F(0)
    for pattern, count in pattern_classes(leaves):
        a = pattern_probability(edges, left, leaves, pattern)
        b = pattern_probability(edges, right, leaves, pattern) - a
        p = a + b * u
        if p <= 0:
            raise ValueError("every site pattern must have positive probability")
        answer += count * b * b / p
    return F(16, 9) * u * u * answer


def certify_envelopes(edges, boxes, leaves, selected):
    boxes = tuple(tuple(map(F, pair)) for pair in boxes)
    if (leaves < 4 or len(edges) != len(boxes)
            or len(edges) != 2 * leaves - 3
            or any(not (0 < lo <= hi <= 1) for lo, hi in boxes)
            or any(hi >= 1 for (a, b), (_, hi) in zip(edges, boxes)
                   if min(a, b) < leaves)):
        raise ValueError("expected a binary tree and valid boxes with positive pendant lengths")
    vertices = 2 * leaves - 2
    graph = [set() for _ in range(vertices)]
    for a, b in edges:
        if not (0 <= a < vertices and 0 <= b < vertices) or a == b or b in graph[a]:
            raise ValueError("expected distinct edges between labelled vertices")
        graph[a].add(b)
        graph[b].add(a)
    visited = {0}
    queue = [0]
    while queue:
        more = graph[queue.pop()] - visited
        visited.update(more)
        queue.extend(more)
    if len(visited) != vertices or any(len(ns) != (1 if i < leaves else 3)
                                       for i, ns in enumerate(graph)):
        raise ValueError("expected a connected binary tree")
    if (not selected or len(set(selected)) != len(selected)
            or any(not 0 <= e < len(edges) or min(edges[e]) < leaves or boxes[e][1] != 1 or boxes[e][0] == 1
                   for e in selected)):
        raise ValueError("selected internal edges must permit collapse")
    # Adding group-based noise on any edge is a tip-pattern Markov channel.
    shortest = tuple(hi for _, hi in boxes)
    return [(e, information(edges, shortest, leaves, e), shortest) for e in selected]


def prior_scale(site_count, edge_count, information_envelope, constant, exponent,
                positive_floor=1e-12):
    if not (site_count >= 1 and edge_count >= 1 and constant > 0
            and 0.5 < exponent < 1 and positive_floor > 0 and information_envelope >= 0):
        raise ValueError("invalid prior budget controls")
    return constant / (edge_count * sqrt(max(information_envelope, positive_floor))
                       * site_count ** exponent)


def truncated_mean(scale, cap):
    if not (scale > 0 and cap > 0):
        raise ValueError("the exponential scale and truncation cap must be positive")
    ratio = cap / scale
    if ratio < 1e-3:
        return cap * (0.5 - ratio / 12 + ratio ** 3 / 720)
    if ratio > 700:
        return scale
    return scale - cap / expm1(ratio)


def truncation_cap(fidelity):
    """Convert an exact lower fidelity to its numerical length."""
    value = F(fidelity)
    if not 0 < value < 1:
        raise ValueError("a fitted edge cap requires fidelity strictly between zero and one")
    if value >= F(1, 2):
        logarithm = log1p(float(value - 1))
    else:
        logarithm = log(value.numerator) - log(value.denominator)
    cap = -3 * logarithm / 4
    if not cap > 0:
        raise ValueError("the edge cap is smaller than the numerical length resolution")
    return cap


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("example", type=Path)
    parser.add_argument("--sites", type=int, default=1000)
    parser.add_argument("--constant", type=float, default=1.0)
    parser.add_argument("--exponent", type=float, default=2 / 3)
    args = parser.parse_args()
    spec = json.loads(args.example.read_text(), parse_float=F)
    selected = spec["selected_edges"]
    records = certify_envelopes(spec["edges"], spec["fidelity_bounds"], spec["leaves"],
                                selected)
    output = []
    for e, information_bound, maximizer in records:
        scale = prior_scale(args.sites, len(selected), float(information_bound),
                            args.constant, args.exponent)
        cap = truncation_cap(spec["fidelity_bounds"][e][0])
        output.append({
            "edge": e,
            "envelope": str(information_bound),
            "corner": list(map(str, maximizer)),
            "scale": scale,
            "truncated_prior_mean": truncated_mean(scale, cap),
        })
    print(json.dumps({
        "one_site_fisher": output,
        "null_posterior_mean_total_variation_bound": min(
            1, 1.5 * args.constant * args.sites ** (0.5 - args.exponent)
        ),
    }, indent=2))


if __name__ == "__main__":
    main()
