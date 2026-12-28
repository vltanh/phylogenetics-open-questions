#!/usr/bin/env python3
"""Exact weighted common-anchor four-cycle compatibility.

Input fields include taxa, anchor, and constraints with a cyclic four-taxon `order` and an
optional nonnegative rational `weight`. The solver returns an explicit single-cycle
network, exact maximum score, and the retained input indices. Subset dynamic
programming uses O((n+m)2^n) arithmetic operations and O(2^n+n+m) memory, where n excludes
the anchor. Intended for small missing-data blocks.
"""
from fractions import Fraction
from itertools import permutations
from pathlib import Path
import argparse
import json


def normalize(data):
    taxa = data["taxa"]
    anchor = data["anchor"]
    if len(set(taxa)) != len(taxa) or anchor not in taxa or len(taxa) < 4:
        raise ValueError("Use at least four distinct taxa, including the anchor")
    variables = tuple(x for x in taxa if x != anchor)
    allowed = set(taxa)
    constraints = []
    support_mid = {}
    thin = True
    for index, row in enumerate(data["constraints"]):
        order = row["order"]
        if len(order) != 4 or len(set(order)) != 4 or not set(order) <= allowed or anchor not in order:
            raise ValueError("Every order must contain four distinct input taxa including the anchor")
        k = order.index(anchor)
        _, a, b, c = order[k:] + order[:k]
        weight = Fraction(str(row.get("weight", 1)))
        if weight < 0:
            raise ValueError("Weights must be nonnegative")
        key = frozenset((a, b, c))
        if key in support_mid and support_mid[key] != b:
            thin = False
        support_mid[key] = b
        constraints.append((a, b, c, weight, index))
    if data.get("require_thin", True) and not thin:
        raise ValueError("Different cycle orders share a four-taxon support. Set require_thin=false to optimize conflicting data")
    return variables, constraints, thin


def satisfied(order, constraint):
    a, b, c = constraint[:3]
    rank = {v: i for i, v in enumerate(order)}
    return rank[a] < rank[b] < rank[c] or rank[c] < rank[b] < rank[a]


def score(order, constraints):
    rank = {v: i for i, v in enumerate(order)}
    return sum((w for a, b, c, w, _ in constraints
                if rank[a] < rank[b] < rank[c] or rank[c] < rank[b] < rank[a]), Fraction(0))


def upper_bound(prefix, constraints):
    """Sum weights of constraints still possible after this prefix."""
    rank = {v: i for i, v in enumerate(prefix)}
    out = Fraction(0)
    for a, b, c, w, _ in constraints:
        if b in rank:
            before = sum(x in rank and rank[x] < rank[b] for x in (a, c))
            possible = before == 1
        else:
            possible = not (a in rank and c in rank)
        if possible:
            out += w
    return out


def cycle_graph(anchor, order):
    ring = [anchor, *order]
    m = len(ring)
    vertices = [f"port:{i}" for i in range(m)] + [f"leaf:{i}" for i in range(m)]
    edges = [[f"port:{i}", f"port:{(i+1)%m}"] for i in range(m)]
    edges += [[f"port:{i}", f"leaf:{i}"] for i, x in enumerate(ring)]
    return {"vertices": vertices, "edges": edges,
            "leaf_labels": {f"leaf:{i}": x for i, x in enumerate(ring)}}


def solve_branch_bound(data):
    variables, constraints, thin = normalize(data)
    total = sum((row[3] for row in constraints), Fraction(0))
    best_order = variables
    best_score = score(variables, constraints)
    best_count = sum(satisfied(variables, c) for c in constraints)
    unit = [(a, b, c, Fraction(1), i) for a, b, c, _, i in constraints]
    visited = 0

    def visit(prefix, remaining):
        nonlocal best_order, best_score, best_count, visited
        visited += 1
        bound = upper_bound(prefix, constraints)
        count_bound = upper_bound(prefix, unit)
        if (bound, count_bound) <= (best_score, best_count):
            return
        if not remaining:
            best_score, best_count, best_order = bound, count_bound, prefix
            return
        candidates = [(upper_bound(prefix + (x,), constraints), i, x)
                      for i, x in enumerate(remaining)]
        for _, i, x in sorted(candidates, key=lambda item: (-item[0], item[1])):
            visit(prefix + (x,), remaining[:i] + remaining[i+1:])

    visit((), variables)
    return {
        "status": "optimal", "thin": thin,
        "compatible": best_count == len(constraints),
        "retained_weight": str(best_score), "total_weight": str(total),
        "circular_order": [data["anchor"], *best_order],
        "satisfied_constraints": [row[4] for row in constraints if satisfied(best_order, row)],
        "search_nodes": visited,
        "network": cycle_graph(data["anchor"], best_order),
        "method": "exact prefix branch-and-bound for Maximum Betweenness",
    }


def solve(data):
    variables, constraints, thin = normalize(data)
    index = {x:i for i,x in enumerate(variables)}
    n = len(variables)
    by_middle = [[] for _ in variables]
    for a,b,c,w,_ in constraints:
        by_middle[index[b]].append((1 << index[a], 1 << index[c], w))
    size = 1 << n
    dp = [None] * size
    predecessor = [None] * size
    dp[0] = (Fraction(0), 0)
    transitions = 0
    for mask in range(size):
        for v in range(n):
            bit = 1 << v
            if mask & bit: continue
            gain = Fraction(0)
            kept = 0
            for a,c,w in by_middle[v]:
                if bool(mask & a) != bool(mask & c):
                    gain += w
                    kept += 1
            nxt = mask | bit
            value = (dp[mask][0] + gain, dp[mask][1] + kept)
            if dp[nxt] is None or value > dp[nxt]:
                dp[nxt] = value
                predecessor[nxt] = (mask,v)
            transitions += 1
    order = []
    mask = size-1
    while mask:
        mask,v = predecessor[mask]
        order.append(variables[v])
    order.reverse()
    total = sum((row[3] for row in constraints),Fraction(0))
    value, kept = dp[-1]
    return {
        "status":"optimal", "thin":thin, "compatible":kept==len(constraints),
        "retained_weight":str(value), "total_weight":str(total),
        "circular_order":[data["anchor"],*order],
        "satisfied_constraints":[row[4] for row in constraints if satisfied(order,row)],
        "states":size, "transitions":transitions,
        "network":cycle_graph(data["anchor"],order),
        "method":"exact subset dynamic programming for Maximum Betweenness",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = solve(json.loads(args.input.read_text()))
    content = json.dumps(result, indent=2) + "\n"
    if args.output:
        with args.output.open("x") as stream:
            stream.write(content)
    else:
        print(content, end="")


if __name__ == "__main__":
    main()
