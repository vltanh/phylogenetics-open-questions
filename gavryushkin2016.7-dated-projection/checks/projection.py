#!/usr/bin/env python3
"""Exact nearest dated time tree, using rational arithmetic only.

Input: {"tree": nested node/leaf JSON, "dates": {"label": "rational", ...}}.
Dates are ages before the present, with larger values older. The output tree
uses pendant extension to time zero; sampling dates remain a separate map.
Zero pendant lengths after trimming represent sampled ancestral marks.
"""
from fractions import Fraction as Q
from itertools import combinations
import json
import sys
sys.dont_write_bytecode = True
from trees import (Node, leaves, normalize, parse, encode, pair_tables,
                   caterpillar_support, reconstruct)


def project(tree, dates):
    tree = normalize(tree)
    vertices = sorted(leaves(tree))
    if len(vertices) < 2:
        raise ValueError("At least two labelled samples are required")
    dates = {int(v): Q(x) for v, x in dates.items()}
    if set(dates) != set(vertices) or any(x < 0 for x in dates.values()):
        raise ValueError("Supply one nonnegative sampling date per label")
    order = sorted(vertices, key=lambda v: (dates[v], v))
    edges = caterpillar_support(tree, order)
    h, _ = pair_tables(tree)
    a = [h[e] for e in edges]
    c = [max(dates[u], dates[v]) for u, v in edges]
    r = [max(x, y) for x, y in zip(a, c)]
    projected = reconstruct(vertices, edges, r)
    squared = sum(((x-y)**2 for x, y in zip(r, a)), Q(0))
    return {"tree": projected, "dates": dates, "edges": edges,
            "input_times": a, "date_thresholds": c, "projected_times": r,
            "squared_distance": squared}


def sampled_ancestor_labels(tree, dates):
    """Labels with zero pendant length after trimming to their dates.

    In the weak completion, multiple equal-date marks may coincide and
    a mark may lie at a multifurcation. This routine preserves all labels.
    """
    out = []
    def visit(t):
        if isinstance(t, int):
            return
        for child in t.children:
            if isinstance(child, int) and dates[child] == t.time:
                out.append(child)
            elif not isinstance(child, int):
                visit(child)
    visit(tree)
    return sorted(out)


def encode_result(result):
    return {"status": "exact nearest point in the fixed-date weak completion",
            "tree": encode(result["tree"]),
            "sampling_dates": {str(v): str(x) for v, x in result["dates"].items()},
            "sampled_ancestor_labels": sampled_ancestor_labels(result["tree"], result["dates"]),
            "support_edges": result["edges"],
            "input_edge_times": list(map(str, result["input_times"])),
            "date_thresholds": list(map(str, result["date_thresholds"])),
            "projected_edge_times": list(map(str, result["projected_times"])),
            "squared_distance": str(result["squared_distance"]),
            "distance": "sqrt(" + str(result["squared_distance"]) + ")"}


def main():
    if sys.argv[1:] == ["--demo"]:
        data = {"tree": {"time": "5", "children": [
            {"time": "2", "children": [0, 1]}, 2]},
            "dates": {"0": "0", "1": "7", "2": "1"}}
    else:
        data = json.load(sys.stdin)
    result = project(parse(data["tree"]), data["dates"])
    print(json.dumps(encode_result(result), indent=2))


if __name__ == "__main__":
    main()
