#!/usr/bin/env python3
"""Exact homology certification from error-free pairwise comparisons.

Input JSON: {"lengths": [..], "queries": [[row,row],..],
             "matches": [[[row,pos],[row,pos]],..]}.
All other residue pairs on a queried row pair are observed nonmatches.
Indices start at zero.  The algorithm does not estimate the observations.
"""
from __future__ import annotations
import argparse
import json
from itertools import combinations
from pathlib import Path


def pair(a, b):
    return tuple(sorted((a, b)))


def residues(lengths):
    if any(type(n) is not int or n < 0 for n in lengths):
        raise ValueError("Lengths must be nonnegative integers")
    return tuple((r, p) for r, n in enumerate(lengths) for p in range(n))


def _coordinate(item):
    if not isinstance(item, (tuple, list)) or len(item) != 2 or any(type(i) is not int for i in item):
        raise ValueError("Expected an integer pair")
    return tuple(item)


def canonical_partition(columns):
    blocks = tuple(sorted(tuple(sorted(_coordinate(x) for x in c)) for c in columns))
    if any(not c for c in blocks):
        raise ValueError("Empty alignment column")
    return blocks


def order_partition(lengths, columns):
    """Return an intrinsic reachability matrix and one display order."""
    columns = canonical_partition(columns)
    universe = residues(lengths)
    flat = [r for c in columns for r in c]
    if sorted(flat) != list(universe):
        raise ValueError("Columns must partition the residues exactly once")
    if any(len({r for r, _ in c}) != len(c) for c in columns):
        raise ValueError("A column contains two residues from one row")
    where = {r: i for i, c in enumerate(columns) for r in c}
    n = len(columns)
    reach = [[False] * n for _ in range(n)]
    for row, length in enumerate(lengths):
        for p in range(length - 1):
            reach[where[row, p]][where[row, p + 1]] = True
    for k in range(n):
        for i in range(n):
            if reach[i][k]:
                for j in range(n):
                    reach[i][j] |= reach[k][j]
    if any(reach[i][i] for i in range(n)):
        raise ValueError("Positive matches contradict row order")
    # A topological order.  Distinct predecessor counts along every path suffice.
    topo = sorted(range(n), key=lambda j: (sum(reach[i][j] for i in range(n)), j))
    return columns, reach, [columns[i] for i in topo]


def observations(columns, queries):
    q = {pair(*_coordinate(x)) for x in queries}
    return {pair(a, b) for c in columns for a, b in combinations(c, 2)
            if pair(a[0], b[0]) in q}


def certify(lengths, queries, matches):
    """Certify uniqueness, or return two distinct, valid completions."""
    universe = residues(lengths)
    q = {pair(*_coordinate(x)) for x in queries}
    if any(len(x) != 2 or x[0] == x[1] or x[0] < 0 or x[1] >= len(lengths) for x in q):
        raise ValueError("A query must name two distinct existing rows")
    m = {pair(_coordinate(a), _coordinate(b)) for a, b in matches}
    parent = {r: r for r in universe}

    def root(r):
        while parent[r] != r:
            parent[r] = parent[parent[r]]
            r = parent[r]
        return r

    for a, b in m:
        if a not in parent or b not in parent or pair(a[0], b[0]) not in q:
            raise ValueError("A positive match is outside the queried residue pairs")
        parent[root(b)] = root(a)
    blocks = {}
    for r in universe:
        blocks.setdefault(root(r), []).append(r)
    columns, reach, display = order_partition(lengths, list(blocks.values()))
    if observations(columns, q) != m:
        raise ValueError("Positive closure contradicts a queried nonmatch")
    for i, j in combinations(range(len(columns)), 2):
        if reach[i][j] or reach[j][i]:
            continue
        if any(pair(a[0], b[0]) in q for a in columns[i] for b in columns[j]):
            continue
        merged = [c for k, c in enumerate(columns) if k not in (i, j)]
        merged.append(columns[i] + columns[j])
        _, _, alternative = order_partition(lengths, merged)
        assert observations(alternative, q) == m
        return {"identified": False, "columns": display, "alternative": alternative,
                "unseparated_columns": [columns[i], columns[j]]}
    return {"identified": True, "columns": display, "queries": len(q)}


def _potential(lengths, columns, q):
    """Integer rank-plus-negative-coverage potential; zero is no information."""
    columns, reach, _ = order_partition(lengths, columns)
    value = 0
    for c in columns:
        parent = {a: a for a in c}

        def root(a):
            while parent[a] != a:
                a = parent[a]
            return a

        for a, b in combinations(c, 2):
            if pair(a[0], b[0]) in q:
                x, y = root(a), root(b)
                if x != y:
                    parent[y] = x
                    value += 1
    for i, j in combinations(range(len(columns)), 2):
        if not reach[i][j] and not reach[j][i]:
            value += any(pair(a[0], b[0]) in q for a in columns[i] for b in columns[j])
    return value


def greedy_certificate(lengths, columns):
    """Greedy set-cover/graphic-rank certificate for a supplied target alignment.

    The observation-only certifier checks the output of this heuristic.
    """
    columns, _, _ = order_partition(lengths, columns)
    candidates = set(combinations(range(len(lengths)), 2))
    full = _potential(lengths, columns, candidates)
    q = set()
    val = 0
    while val < full:
        choices = [(_potential(lengths, columns, q | {e}) - val, e)
                   for e in sorted(candidates - q)]
        gain, e = max(choices, key=lambda x: (x[0], tuple(-v for v in x[1])))
        if gain <= 0:
            raise AssertionError("A complete query graph must identify the target")
        q.add(e)
        val += gain
    result = certify(lengths, q, observations(columns, q))
    assert result["identified"]
    assert canonical_partition(result["columns"]) == canonical_partition(columns)
    return {"queries": sorted(q), "count": len(q), "certificate": result}


def reduction(n, edges):
    """Literal guarded incidence MSA and source-graph query coordinates."""
    if type(n) is not int or n < 1:
        raise ValueError("Expected a positive vertex count")
    edges = sorted({pair(*_coordinate(e)) for e in edges})
    if not edges or any(a == b or a < 0 or b >= n for a, b in edges):
        raise ValueError("Require a nonempty simple graph on rows 0,...,n-1")
    backbone = n
    topics = []
    reps = []
    for a, b in edges:
        topics += [{a, b}, {backbone, a, b}]
        reps += [a, backbone]
    supports = []
    guards = set()
    for i, topic in enumerate(topics):
        supports.append(topic)
        if i + 1 < len(topics):
            z = n + 1 + i
            supports += [{reps[i], z}, {z, reps[i + 1]}]
            guards |= {pair(reps[i], z), pair(z, reps[i + 1])}
    lengths = [0] * (n + 2 * len(edges))
    columns = []
    for support in supports:
        column = []
        for r in sorted(support):
            column.append((r, lengths[r]))
            lengths[r] += 1
        columns.append(tuple(column))
    return {"lengths": lengths, "columns": columns, "edges": edges,
            "guards": sorted(guards), "backbone": backbone,
            "offset": 5 * len(edges) - 2}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("certify", "greedy", "reduction"))
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    x = json.loads(args.input.read_text())
    if args.mode == "certify":
        out = certify(x["lengths"], x["queries"], x["matches"])
    elif args.mode == "greedy":
        out = greedy_certificate(x["lengths"], x["columns"])
    else:
        out = reduction(x["vertices"], x["edges"])
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
