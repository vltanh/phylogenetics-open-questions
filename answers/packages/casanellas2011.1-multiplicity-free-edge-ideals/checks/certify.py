#!/usr/bin/env python3
"""Exact vertex-margin and interior-edge-swap certificates.

The data format is independent of group models. A configuration is a list of
local cells, one per vertex in preorder. A cell is (incoming, outgoing, payload),
where payload is any hashable local label. Edges match incoming/outgoing colours.
The algorithm changes only whole subtrees and emits an independently replayable
certificate. No floating-point arithmetic, Gröbner-basis oracle or Lean runtime
is used.
"""
from __future__ import annotations

import argparse
import json
from collections import Counter, defaultdict, deque
from pathlib import Path


def freeze(x):
    if isinstance(x, (list, tuple)):
        return tuple(freeze(y) for y in x)
    if isinstance(x, dict):
        return tuple(sorted((k, freeze(v)) for k, v in x.items()))
    return x


def shape_data(parents):
    """Validate a preorder-labelled rooted tree and return children/subtrees."""
    if not parents or parents[0] != -1:
        raise ValueError("The first vertex must be the unique root, with parent -1")
    children = [[] for _ in parents]
    for v in range(1, len(parents)):
        if not isinstance(parents[v], int) or not 0 <= parents[v] < v:
            raise ValueError("Every parent must precede its child")
        children[parents[v]].append(v)
    desc = [None] * len(parents)
    for v in reversed(range(len(parents))):
        desc[v] = (v,) + tuple(w for c in children[v] for w in desc[c])
    return children, desc


def legal(parents, row):
    children, _ = shape_data(parents)
    if len(row) != len(parents):
        return False
    for v, cell in enumerate(row):
        if len(cell) != 3 or len(cell[1]) != len(children[v]):
            return False
        for k, c in enumerate(children[v]):
            if row[c][0] != cell[1][k]:
                return False
    return True


def signature(table):
    if not table:
        return ()
    return tuple(frozenset(Counter(row[v] for row in table).items())
                 for v in range(len(table[0])))


def make_certificate(parents, source, target):
    """Return None exactly when local marginals differ; otherwise a certificate.

    This implementation uses direct row searches and explicit subtree updates.
    Its number of exchanges is at most (d-1)(v-1). A simple implementation bound
    is O(d^2 v + d v^2) local-cell operations, excluding input encoding costs.
    """
    source = tuple(freeze(row) for row in source)
    target = tuple(freeze(row) for row in target)
    if len(source) != len(target):
        return None
    if not all(legal(parents, row) for row in source + target):
        raise ValueError("Every input row must satisfy all edge-colour equations")
    if signature(source) != signature(target):
        return None
    _, desc = shape_data(parents)
    d = len(source)
    bins = defaultdict(deque)
    for j, row in enumerate(source):
        bins[row[0]].append(j)
    permutation = [bins[row[0]].popleft() for row in target]
    current = [list(source[j]) for j in permutation]
    moves = []
    for v in range(1, len(parents)):
        for i in range(max(0, d - 1)):
            if current[i][v] == target[i][v]:
                continue
            j = next(j for j in range(i + 1, d) if current[j][v] == target[i][v])
            assert current[i][v][0] == current[j][v][0]
            for w in desc[v]:
                current[i][w], current[j][w] = current[j][w], current[i][w]
            moves.append([v, i, j])
        assert all(current[i][v] == target[i][v] for i in range(d))
    assert tuple(map(tuple, current)) == target
    assert len(moves) <= max(0, d - 1) * (len(parents) - 1)
    return {"row_permutation": permutation, "moves": moves,
            "move_bound": max(0, d - 1) * (len(parents) - 1)}


def verify_certificate(parents, source, target, certificate):
    """Replay solely from the advertised moves, without the construction logic."""
    source = tuple(freeze(row) for row in source)
    target = tuple(freeze(row) for row in target)
    if len(source) != len(target):
        return False
    if not all(legal(parents, row) for row in source + target):
        return False
    _, desc = shape_data(parents)
    d = len(source)
    permutation = certificate["row_permutation"]
    if sorted(permutation) != list(range(d)):
        return False
    current = [list(source[j]) for j in permutation]
    for v, i, j in certificate["moves"]:
        if not (0 < v < len(parents) and 0 <= i < d and 0 <= j < d and i != j):
            return False
        if current[i][v][0] != current[j][v][0]:
            return False
        before = signature(tuple(map(tuple, current)))
        for w in desc[v]:
            current[i][w], current[j][w] = current[j][w], current[i][w]
        if not legal(parents, current[i]) or not legal(parents, current[j]):
            return False
        if signature(tuple(map(tuple, current))) != before:
            return False
    return (tuple(map(tuple, current)) == target and
            len(certificate["moves"]) <= max(0, d - 1) * (len(parents) - 1))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON containing parents, source, target")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    cert = make_certificate(data["parents"], data["source"], data["target"])
    result = {"same_vertex_margins": cert is not None, "certificate": cert}
    if cert is not None:
        result["replay_verified"] = verify_certificate(
            data["parents"], data["source"], data["target"], cert)
    text = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
