#!/usr/bin/env python3
"""Encode a cut threshold on a simple cubic graph as a binary refinement instance."""

import argparse
import json
from pathlib import Path


def validate_graph(n, pairs, degree):
    if type(n) is not int or n <= degree:
        raise ValueError("the vertex count must exceed the required degree")
    seen = set()
    adj = [[] for _ in range(n)]
    for i, (v, w) in enumerate(pairs):
        if any(type(x) is not int or not 0 <= x < n for x in (v, w)):
            raise ValueError("invalid vertex")
        key = frozenset((v, w))
        if v == w or key in seen:
            raise ValueError("simple graph required")
        seen.add(key)
        adj[v].append((w, i))
        adj[w].append((v, i))
    if any(len(neighbors) != degree for neighbors in adj):
        raise ValueError(f"all degrees must be {degree}")
    return adj


def prism(n, pairs):
    validate_graph(n, pairs, 3)
    return list(pairs) + [(n+v, n+w) for v, w in pairs] + [(v, n+v) for v in range(n)]


def sign_edges(n, pairs):
    """Take an Euler circuit in each component and alternate the literal signs."""
    adj = validate_graph(n, pairs, 4)
    used = set()
    signs = [None] * len(pairs)
    for start in range(n):
        if not adj[start]:
            continue
        stack = [(start, None)]
        tour = []
        while stack:
            v, incoming = stack[-1]
            if not adj[v]:
                stack.pop()
                if incoming is not None:
                    tour.append(incoming)
                continue
            w, edge = adj[v].pop()
            if edge not in used:
                used.add(edge)
                stack.append((w, edge))
        assert len(tour) % 2 == 0
        for pos, index in enumerate(tour):
            signs[index] = pos % 2
    assert None not in signs
    return [(u, v, b) for (u, v), b in zip(pairs, signs)]


def observations(n, signed):
    rows = []
    for u, v, sign in signed:
        block = "0011" if sign else "1100"
        rows.append("0" + "".join(block if i in (u, v) else "0101" for i in range(n)) + "1")
    return rows


def encode(n, pairs, threshold):
    graph = prism(n, pairs)
    if type(threshold) is not int or not 0 <= threshold <= len(pairs):
        raise ValueError("cut threshold outside the edge range")
    variables = 2*n
    signed = sign_edges(variables, graph)
    target = 2*threshold + n
    baseline = 2*variables * (2*variables - 2)
    return {"variables": variables, "characters": observations(variables, signed),
            "signed_edges": signed, "cut_threshold": target, "baseline": baseline,
            "budget": baseline + (len(graph) - target)//2}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    try:
        data = json.loads(args.input.read_text())
        print(json.dumps(encode(data["vertices"], data["edges"], data["threshold"]), indent=2))
    except (ValueError, TypeError, KeyError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
