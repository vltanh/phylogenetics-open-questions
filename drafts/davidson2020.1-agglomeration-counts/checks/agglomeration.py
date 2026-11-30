#!/usr/bin/env python3
"""Exact count of Davidson--Martin del Campo agglomeration orders.

Input: a JSON adjacency list for the internal skeleton, e.g. [[1],[0,2],[1]].
All arithmetic is integer arithmetic.  O(m) arithmetic operations; integer bit
cost is not treated as constant.  Leaf names/edge lengths play no role.
"""
import argparse
import json
from math import factorial


def validate_tree(adj):
    n = len(adj)
    if not n:
        raise ValueError("the internal skeleton must be nonempty")
    rows = [set(row) for row in adj]
    for u, row in enumerate(adj):
        if len(set(row)) != len(row) or u in row:
            raise ValueError("loops or duplicate edges")
        for v in row:
            if not isinstance(v, int) or not 0 <= v < n or u not in rows[v]:
                raise ValueError("adjacency must be symmetric with vertices 0,...,m-1")
    parent = [-1] * n
    parent[0] = 0
    order = [0]
    for u in order:
        for v in adj[u]:
            if v == parent[u]:
                continue
            if parent[v] != -1:
                raise ValueError("cycle")
            parent[v] = u
            order.append(v)
    if len(order) != n:
        raise ValueError("disconnected graph")
    return parent, order


def root_counts(adj):
    """Return counts conditioned on each internal vertex carrying infinity."""
    parent, order = validate_tree(adj)
    n = len(adj)
    size = [1] * n
    for u in reversed(order[1:]):
        size[parent[u]] += size[u]
    den = 1
    for u in order[1:]:
        den *= size[u]
    first, rem = divmod(factorial(n - 1), den)
    if rem:
        raise ArithmeticError("hook quotient must be integral")
    counts = [0] * n
    counts[0] = first
    for v in order[1:]:
        numerator = counts[parent[v]] * size[v]
        counts[v], rem = divmod(numerator, n - size[v])
        if rem:
            raise ArithmeticError("reroot quotient must be integral")
    return counts


def count(adj):
    return sum(root_counts(adj))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("adjacency", help="JSON file containing the internal adjacency list")
    args = parser.parse_args()
    with open(args.adjacency) as source:
        adj = json.load(source)
    values = root_counts(adj)
    print(json.dumps({"internal_vertices": len(adj), "taxa_if_binary": len(adj) + 2 if max(map(len, adj)) <= 3 else None,
                      "agglomeration_orders": sum(values),
                      "orders_by_infinity_vertex": values,
                      "nj_regions_after_final_tie_identification": sum(values) // 2
                        if len(adj) >= 2 and max(map(len, adj)) <= 3 else None}, indent=2))


if __name__ == "__main__":
    main()
