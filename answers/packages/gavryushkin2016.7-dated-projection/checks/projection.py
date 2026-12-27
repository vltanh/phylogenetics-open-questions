#!/usr/bin/env python3
"""Exact nearest dated time tree, using rational arithmetic only.

Input: {"tree": nested node/leaf JSON, "dates": {"label": "rational", ...}}.
Dates are ages before the present, with larger values older. The output tree
uses pendant extension to time zero. Sampling dates remain a separate map.
Zero pendant lengths after trimming represent sampled ancestral marks.
"""
from fractions import Fraction as Q
import json
import sys
sys.dont_write_bytecode = True
from trees import ( leaves, normalize, parse, encode, pair_tables,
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


def integer_tree(tree, dates):
    """Scale times so every change of optimal membership is integral."""
    from math import lcm

    vertices = sorted(leaves(tree))
    n = len(vertices)
    if n < 2 or set(dates) != set(vertices) or any(q < 0 for q in dates.values()):
        raise ValueError("Supply a nonnegative date for each label of a nontrivial tree")
    def times(v):
        if isinstance(v, int):
            return
        yield v.time
        for c in v.children:
            yield from times(c)
    ages = list(times(tree)) + list(dates.values())
    scale = lcm(*(x.denominator for x in ages)) * lcm(*range(1, 2*n+1))
    cap = int(max(ages) * scale)
    nodes = []
    def visit(v, parent):
        leaf = isinstance(v,int)
        birth = 0 if leaf else int(v.time*scale)
        kids = () if leaf else tuple(visit(c,birth) for c in v.children)
        label = v if leaf else None
        nodes.append((birth,parent,label,kids))
        return len(nodes)-1
    visit(tree,cap)
    return scale, cap, nodes, {i:int(x*scale) for i,x in dates.items()}


def cutoff(nodes, dates, t, target):
    """Minimum level cost, preferring a late target in case of equality."""
    def add(x,y):
        return x[0]+y[0], x[1]+y[1]
    dp = []
    for birth,parent,label,children in nodes:
        weight = max(t-birth,0)-max(t-parent,0)
        if label is not None:
            full = (2*t-dates[label], -int(label==target))
            missing = (0,0)
        else:
            full = (0,0)
            missing = None
            for j in children:
                take, skip = dp[j]
                candidate = add(full,skip)
                if missing is not None:
                    candidate = min(candidate,add(missing,min(take,skip)))
                missing = candidate
                full = add(full,take)
        dp.append(((full[0]-weight,full[1]),missing))
    cost, flag = min(dp[-1])
    return cost, flag == -1


def joint_project(tree, dates):
    """Exact nearest feasible pair when sampling dates can move."""
    tree = normalize(tree)
    dates = {int(i):Q(x) for i,x in dates.items()}
    scale, cap, nodes, scaled = integer_tree(tree,dates)
    fitted = {}
    for i in scaled:
        lo, hi = 0, cap+1
        while hi-lo > 1:
            mid = (lo+hi)//2
            if cutoff(nodes,scaled,mid,i)[1]:
                lo = mid
            else:
                hi = mid
        fitted[i] = Q(lo,scale)
    answer = project(tree,fitted)
    answer["tree_squared_distance"] = answer["squared_distance"]
    answer["date_squared_distance"] = sum((fitted[i]-dates[i])**2 for i in dates)
    answer["squared_distance"] += answer["date_squared_distance"]
    return answer


def main():
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--joint",action="store_true",help="Fit both tree and sampling dates")
    parser.add_argument("--demo",action="store_true")
    args = parser.parse_args()
    if args.demo:
        data = {"tree": {"time": "5", "children": [
            {"time": "2", "children": [0, 1]}, 2]},
            "dates": {"0": "0", "1": "7", "2": "1"}}
    else:
        data = json.load(sys.stdin,parse_float=Q)
    solve = joint_project if args.joint else project
    result = solve(parse(data["tree"]), data["dates"])
    output = encode_result(result)
    if args.joint:
        output["status"] = "exact nearest feasible tree and sampling dates"
        for key in ("tree_squared_distance","date_squared_distance"):
            output[key] = str(result[key])
    print(json.dumps(output,indent=2))


if __name__ == "__main__":
    main()
