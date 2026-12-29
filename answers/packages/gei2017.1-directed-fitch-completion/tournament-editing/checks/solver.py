#!/usr/bin/env python3
"""Round a supplied directed-cograph cotree without increasing tournament edit cost.

Provide a tournament matrix, a cotree and optional weight matrix in JSON.
Modes are parallel, series, forward, backward. Leaves are integer vertex IDs.
Weights are optional nonnegative symmetric integer prices, one price per arc edit.
The order and costs refer to the supplied candidate.
"""

import argparse
import json
import sys

MODES = {"parallel", "series", "forward", "backward"}


def leaves(c):
    if type(c) is int:
        return (c,)
    if not isinstance(c, (list, tuple)) or len(c) != 3 or not isinstance(c[0], str) or c[0] not in MODES:
        raise ValueError("A cotree is an integer leaf or [mode,left,right].")
    return leaves(c[1]) + leaves(c[2])


def graph(c):
    """Literal directed edge set of a cotree."""
    if type(c) is int:
        return set()
    mode, l, r = c
    a, b = leaves(l), leaves(r)
    result = graph(l) | graph(r)
    if mode in {"series", "forward"}:
        result.update((x, y) for x in a for y in b)
    if mode in {"series", "backward"}:
        result.update((y, x) for x in a for y in b)
    return result


def ordered_graph(order):
    return {(x, y) for i, x in enumerate(order) for y in order[i + 1:]}


def arc_cost(tournament, w, target):
    return sum(w[x][y] for x in range(len(tournament)) for y in range(len(tournament))
               if bool(tournament[x][y]) != ((x, y) in target))


def feedback(tournament, w, order):
    return sum(w[x][y] for i, x in enumerate(order) for y in order[i + 1:]
               if tournament[y][x])


def round_cotree(tournament, w, c):
    if type(c) is int:
        return [c]
    mode, left, right = c
    lo = round_cotree(tournament, w, left)
    ro = round_cotree(tournament, w, right)
    if mode == "forward":
        return lo + ro
    if mode == "backward":
        return ro + lo
    lr = sum(w[x][y] for x in lo for y in ro if tournament[y][x])
    rl = sum(w[x][y] for x in lo for y in ro if tournament[x][y])
    return lo + ro if lr <= rl else ro + lo


def validate(t, w, c):
    n = len(t)
    if n == 0:
        raise ValueError("Use the empty graph directly for zero vertices.")
    if len(w) != n or any(len(row) != n for row in t) or any(len(row) != n for row in w):
        raise ValueError("Matrices must be square.")
    if any(t[i][i] != 0 for i in range(n)):
        raise ValueError("Tournament loops must be zero.")
    if any(type(t[i][j]) not in (int, bool) or t[i][j] not in (0, 1) for i in range(n) for j in range(n)):
        raise ValueError("Tournament entries must be binary.")
    if any(t[i][j] + t[j][i] != 1 for i in range(n) for j in range(i + 1, n)):
        raise ValueError("Exactly one direction is required for each distinct pair.")
    if any(type(w[i][j]) is not int or w[i][j] < 0 or w[i][j] != w[j][i]
           for i in range(n) for j in range(n)):
        raise ValueError("Weights must be nonnegative symmetric integers.")
    if sorted(leaves(c)) != list(range(n)):
        raise ValueError("The cotree must contain each vertex exactly once.")


def solve(data):
    t, c = data["tournament"], data["cotree"]
    n = len(t)
    w = data.get("weights", [[int(i != j) for j in range(n)] for i in range(n)])
    validate(t, w, c)
    order = round_cotree(t, w, c)
    before = arc_cost(t, w, graph(c))
    target = ordered_graph(order)
    after = arc_cost(t, w, target)
    backwards = feedback(t, w, order)
    added = sum(w[i][j] for i, j in target if not t[i][j])
    removed = sum(w[i][j] for i in range(n) for j in range(n) if t[i][j] and (i, j) not in target)
    assert added == removed == backwards and after == added + removed and after <= before
    return {"order": order, "cotree_edit_cost": before, "order_edit_cost": after,
            "feedback_weight": backwards, "insertions": added, "deletions": removed}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", help="JSON input file (standard input by default)")
    args = parser.parse_args()
    with open(args.input) if args.input else sys.stdin as handle:
        result = solve(json.load(handle))
    print(json.dumps(result, indent=2))
