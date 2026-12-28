"""Exact tip support and least-cost characters with a prescribed Fitch root set."""
from __future__ import annotations

import argparse
import json
from fractions import Fraction
from itertools import product
from math import inf
from pathlib import Path


def odd_support(states: int, height: int, set_size: int = 1) -> int:
    """Minimum copies of a for a prescribed feasible root set containing a."""
    if states < 3 or states % 2 == 0 or height < 0:
        raise ValueError("expected an odd alphabet of at least three and a nonnegative height")
    if not 1 <= set_size <= states or (set_size - 1).bit_length() > height:
        raise ValueError("infeasible root set size")
    p = (states + 1) // 2
    k, j = divmod(max(0, height + 1 - set_size), p)
    return (((p + j) << k) + p - 1) // p


def even_initial(states: int, height: int) -> int:
    """Exact singleton count through height r for an even alphabet r."""
    if states < 2 or states % 2 or not 0 <= height <= states:
        raise ValueError("expected an even alphabet r >= 2 and height in [0,r]")
    p = states // 2
    if height == 0:
        return 1
    if height <= p:
        return 2
    return 3 if 2 * height <= 3 * p + 1 else 4


def _combine(left, right, r):
    """Minimize over child set sizes and membership of the focal state 0."""
    costs, trace = {}, {}
    for size in range(1, r + 1):
        for a_left, a_right in product((0, 1), repeat=2):
            focal = a_left & a_right
            common = size - focal
            # For an intersection, every permitted right size lies in [lo, hi].
            # Precompute the cheapest such size for each upper endpoint.
            lo = max(1, common + a_right)
            prefix = {}
            best = (inf, 0)
            for j in range(lo, r + 1):
                best = min(best, (right.get((j, a_right), inf), j))
                prefix[j] = best
            for (i, flag), lc in left.items():
                if flag != a_left:
                    continue
                opts = []
                if common <= i - a_left:
                    hi = min(r, r - 1 + common - (i - a_left) + a_right)
                    if hi >= lo:
                        rc, j = prefix[hi]
                        opts.append((focal, "inter", rc, j))
                if not (a_left and a_right):
                    j = size - i
                    rc = right.get((j, a_right), inf)
                    opts.append((a_left | a_right, "union", rc, j))
                for bit, operation, rc, j in opts:
                    key = size, bit
                    if size - bit <= r - 1 and lc + rc < costs.get(key, inf):
                        costs[key] = lc + rc
                        trace[key] = operation, i, a_left, j, a_right
    return costs, trace


def _tree_order(children, tips):
    vertices = children.keys() | tips.keys()
    if children.keys() & tips.keys():
        raise ValueError("internal nodes and tips must be disjoint")
    seen_children = set()
    for edges in children.values():
        if len(edges) != 2:
            raise ValueError("each internal node must have two children")
        for child in edges:
            if child not in vertices or child in seen_children:
                raise ValueError("unknown child or repeated incoming edge")
            seen_children.add(child)
    roots = vertices - seen_children
    if len(roots) != 1:
        raise ValueError("expected one root")
    root, = roots
    order, stack = [], [root]
    while stack:
        v = stack.pop()
        order.append(v)
        stack.extend(children.get(v, ()))
    if len(order) != len(vertices):
        raise ValueError("disconnected cycle in the input")

    return root, order


def fit(states, children, tips, root_set=(0,)):
    """Return minimum cost and an attaining coloring, or (inf, None).

    children maps each internal node to two children. tips maps each tip to
    (cost for a non-focal label, cost for focal label 0); None forbids a choice.
    All finite costs are exact rationals. The alphabet is range(states).
    """
    if type(states) is not int or states < 2:
        raise ValueError("alphabet size must be an integer of at least two")
    target = frozenset(root_set)
    if not target or any(type(c) is not int or not 0 <= c < states for c in target):
        raise ValueError("root set must be a nonempty subset of the alphabet")
    root, order = _tree_order(children, tips)
    tables, trace = {}, {}
    for v in reversed(order):
        if v in tips:
            if len(tips[v]) != 2:
                raise ValueError("each tip needs two costs")
            tables[v] = {(1, bit): Fraction(value) for bit, value in enumerate(tips[v])
                         if value is not None}
        else:
            l, r = children[v]
            tables[v], trace[v] = _combine(tables.pop(l), tables.pop(r), states)
    optimum = tables[root].get((len(target), int(0 in target)), inf)
    if optimum == inf:
        return inf, None

    def add_focal(values, bit):
        return frozenset(values) | ({0} if bit else set())

    labels, pending = {}, [(root, target)]
    while pending:
        v, desired = pending.pop()
        if v in tips:
            labels[v], = desired
            continue
        op, i, b, j, c = trace[v][len(desired), int(0 in desired)]
        inside = [k for k in range(1, states) if k in desired]
        if op == "union":
            L, R = inside[:i-b], inside[i-b:]
        else:
            spare = [k for k in range(1, states) if k not in desired]
            l_extra = i-b-len(inside)
            r_extra = j-c-len(inside)
            L = inside + spare[:l_extra]
            R = inside + spare[l_extra:l_extra+r_extra]
        l, r = children[v]
        pending.extend(((l, add_focal(L, b)), (r, add_focal(R, c))))
    return optimum, labels


def audit(alphabet, children, tips, focal, weights=None):
    """For a fully observed site, find least-cost tip edits for either failure.

    Each tip has one named state. Its edit price defaults to one, and a None
    price fixes its observation. Returns original and resulting root sets and
    named edits. All computations use the ordinary unordered Fitch rule.
    """
    names = tuple(alphabet)
    if len(names) < 2 or len(set(names)) != len(names) or focal not in names:
        raise ValueError("expected distinct alphabet labels including the focal state")
    bits = {c: 1 << i for i, c in enumerate(names)}
    root, order = _tree_order(children, tips)
    weights = {} if weights is None else weights
    if not weights.keys() <= tips.keys():
        raise ValueError("edit weights must refer to tips")
    observed, tables, trace = {}, {}, {}
    for v in reversed(order):
        if v in tips:
            original = tips[v]
            if original not in bits:
                raise ValueError("tip observation outside the alphabet")
            w = weights.get(v, 1)
            if w is not None:
                w = Fraction(w)
                if w < 0:
                    raise ValueError("edit prices must be nonnegative")
            observed[v] = bits[original]
            tables[v] = {bits[original]: 0} if w is None else {
                mask: (0 if c == original else w) for c, mask in bits.items()}
            continue
        l, r = children[v]
        observed[v] = (observed[l] & observed[r]) or (observed[l] | observed[r])
        costs, choices = {}, {}
        left, right = tables.pop(l), tables.pop(r)
        for x, lc in left.items():
            for y, rc in right.items():
                out = (x & y) or (x | y)
                if lc + rc < costs.get(out, inf):
                    costs[out] = lc + rc
                    choices[out] = x, y
        tables[v], trace[v] = costs, choices

    def letters(mask):
        return [c for c, bit in bits.items() if mask & bit]

    def witness(eligible):
        candidates = ((value,out) for out,value in tables[root].items() if eligible(out))
        cost, target = min(candidates, default=(inf, 0))
        if not target:
            return None
        edits, pending = {}, [(root, target)]
        while pending:
            v, out = pending.pop()
            if v in tips:
                if out != observed[v]:
                    edits[v] = names[out.bit_length()-1]
            else:
                l, r = children[v]
                x, y = trace[v][out]
                pending.extend(((l,x),(r,y)))
        return {"cost": str(cost), "root_set": letters(target), "edits": edits}

    a = bits[focal]
    return {"original_root_set": letters(observed[root]),
            "lose_unique": witness(lambda out: out != a),
            "exclude": witness(lambda out: not out & a)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmd = parser.add_subparsers(dest="action", required=True)
    count = cmd.add_parser("count", help="exact odd-alphabet support threshold")
    count.add_argument("states", type=int)
    count.add_argument("height", type=int)
    count.add_argument("--set-size", type=int, default=1)
    instance = cmd.add_parser("fit", help="minimum-cost tip labeling for a root set")
    instance.add_argument("instance", type=Path, help="JSON with states, children, tips, root_set")
    site = cmd.add_parser("audit", help="exact edit costs for a fully observed site")
    site.add_argument("instance", type=Path, help="JSON with alphabet, children, tips, focal, optional weights")
    args = parser.parse_args()
    if args.action == "count":
        print(odd_support(args.states, args.height, args.set_size))
    else:
        with args.instance.open() as source:
            data = json.load(source, parse_float=Fraction)
        if args.action == "audit":
            print(json.dumps(audit(**data)))
            return
        cost, labels = fit(**data)
        print(json.dumps({"cost": str(cost) if labels is not None else None, "labels": labels}))


if __name__ == "__main__":
    main()
