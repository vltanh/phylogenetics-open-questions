#!/usr/bin/env python3
"""Decide quartet consistency for references 0 and 1, with a binary tree witness."""

import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path


def validate(n, records, ambient=False):
    if type(n) is not int or n < 2:
        raise ValueError("n must include distinct reference labels 0 and 1")
    if not isinstance(records, list):
        raise ValueError("quartets must be a list")
    seen = set()
    for q in records:
        if not isinstance(q, (list, tuple)) or len(q) != 4:
            raise ValueError("expected a quartet [a,b,c,d]")
        if not all(type(v) is int and 0 <= v < n for v in q) or len(set(q)) != 4:
            raise ValueError("each quartet needs distinct labels in range")
        if 0 not in q and 1 not in q:
            raise ValueError("each quartet must use 0 or 1")
        key = frozenset((frozenset(q[:2]), frozenset(q[2:])))
        if key in seen:
            raise ValueError("duplicate resolution up to pair symmetries")
        seen.add(key)
    if not ambient and len({v for q in records for v in q}) != n:
        raise ValueError("supply --ambient for unused taxa")


def expand(n, records, mode, steps):
    """Return a padded instance. Fresh labels are numbered in order of creation."""
    validate(n, records, mode == "ambient")
    if type(steps) is not int or steps < 0:
        raise ValueError("steps must be a nonnegative integer")
    qs = list(records)
    for _ in range(steps):
        if mode == "balanced":
            qs.extend([(0, n, n+1, n+2), (1, n+3, n+4, n+5)])
            n += 6
        elif mode == "dense":
            qs.extend((0, n, u, v) for u, v in combinations(range(2, n), 2))
            n += 1
        elif mode == "anchor":
            qs.append((0, 2, n, n+1))
            n += 2
        elif mode == "ambient":
            n += 2
        else:
            raise ValueError("unknown expansion")
    validate(n, qs, mode == "ambient")
    return n, qs


def reduce_records(n, records):
    freq = Counter(v for q in records for v in q)
    labels = [v for v in range(n) if v < 2 or freq[v] >= 2]
    core = []
    pivot = {}
    for q in records:
        for i, v in enumerate(q):
            if v >= 2 and freq[v] == 1:
                pivot[v] = q[i ^ 1]
                break
        else:
            core.append(q)
    return labels, core, pivot, freq


def table(labels, core):
    """An entry of -1 rejects a subset. Zero denotes a leaf and a positive mask a split."""
    bit = {v: 1 << i for i, v in enumerate(labels)}
    records = [(bit[a] | bit[b], bit[c] | bit[d]) for a, b, c, d in core]
    split = [-1] * (1 << len(labels))
    for v in bit.values():
        split[v] = 0
    for s in range(1, len(split)):
        if split[s] == 0:
            continue
        pairs = [(p, q) for p, q in records if ((p | q) & s).bit_count() >= 3]
        a = (s-1) & s
        while a:
            b = s ^ a
            if split[a] >= 0 and split[b] >= 0 and all(
                    (a & p) == p or (a & q) == q or (b & p) == p or (b & q) == q
                    for p, q in pairs):
                split[s] = a
                break
            a = (a-1) & s
    return split


def reconstruct(n, labels, pivot, split):
    """Internal node n+i has the children listed at i. The root is explicit."""
    children = []
    parents = {}

    def fork(a, b):
        parent = n + len(children)
        children.append([a, b])
        parents[a], parents[b] = (parent, 0), (parent, 1)
        return parent

    def recover(s):
        a = split[s]
        if a == 0:
            return labels[s.bit_length()-1]
        return fork(recover(a), recover(s ^ a))

    root = recover(len(split)-1)
    missing = set(range(n)).difference(labels, pivot)
    for v in sorted(missing):
        root = fork(root, v)
    for v, mate in pivot.items():
        parent, slot = parents[mate]
        children[parent-n][slot] = fork(mate, v)
    return {"root": root, "children": children}


def solve(n, records, ambient=False):
    validate(n, records, ambient)
    labels, core, pivot, freq = reduce_records(n, records)
    split = table(labels, core)
    active = len(freq) == n
    report = {"n": n, "m": len(records), "active": active, "x": freq[0], "y": freq[1],
              "slack": 6*max(freq[0], freq[1])+2-n if active else None,
              "excess": sum(max(freq[v]-1, 0) for v in range(2, n)),
              "overlap": sum(0 in q and 1 in q for q in records),
              "core_labels": labels, "core_records": len(core), "consistent": split[-1] >= 0}
    if split[-1] >= 0:
        report["tree"] = reconstruct(n, labels, pivot, split)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path, help="JSON object with n and quartets")
    parser.add_argument("--ambient", action="store_true", help="allow unused taxa")
    parser.add_argument("--expand", choices=["balanced", "dense", "anchor", "ambient"])
    parser.add_argument("--steps", type=int, default=1, help="rounds of the selected expansion")
    opts = parser.parse_args()
    try:
        data = json.loads(opts.instance.read_text())
        n, qs = data["n"], data["quartets"]
        if opts.expand:
            n, qs = expand(n, qs, opts.expand, opts.steps)
        result = solve(n, qs, opts.ambient or opts.expand == "ambient")
        if opts.expand:
            result["quartets"] = qs
        print(json.dumps(result, indent=2))
    except (ValueError, OSError, KeyError, TypeError) as e:
        parser.error(str(e))


if __name__ == "__main__":
    main()
