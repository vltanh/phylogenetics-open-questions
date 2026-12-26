#!/usr/bin/env python3
"""Exact B-rule closure on arbitrary quartet tables; standard library only.

JSON input: {"taxa": [0,1,...], "seeds": [[...], ...], "splits": [...]}.
A split entry is {"quartet": [a,b,c,d], "cherry": [a,b]}; its complement
is the other cherry.  Omitting `splits` uses the ordered-caterpillar table.
Explicit tables must include every quartet that the algorithm queries.
"""

from __future__ import annotations

import argparse
import json
from collections import deque
from itertools import combinations
from pathlib import Path


def quartet(xs):
    q = tuple(sorted(xs))
    if len(q) != 4 or len(set(q)) != 4:
        raise ValueError(f"Not a four-element quartet: {xs!r}")
    return q


def caterpillar_cherries(q):
    q = tuple(sorted(q))
    return frozenset((frozenset(q[:2]), frozenset(q[2:])))


def envelope(seeds):
    """Merge any two support blocks intersecting in at least three taxa."""
    blocks = [(frozenset(q), 1) for q in sorted(set(seeds))]
    merges = 0
    while True:
        found = None
        for i, (a, _) in enumerate(blocks):
            for j in range(i + 1, len(blocks)):
                if len(a & blocks[j][0]) >= 3:
                    found = (i, j)
                    break
            if found:
                break
        if found is None:
            return blocks, merges
        i, j = found
        a, s = blocks[i]
        b, t = blocks[j]
        blocks = [v for k, v in enumerate(blocks) if k not in (i, j)]
        blocks.append((a | b, s + t))
        merges += 1


def b_closure(seeds, cherries=caterpillar_cherries):
    """Queue closure, restricted to the support of the initial B-quartets.

The table is only queried for fixed cherries; existing B labels always take
precedence. Each B quartet is queued once. `scans` counts all replacement
neighbours, including ones that are not yet B.
"""
    known = {quartet(q) for q in seeds}
    active = frozenset().union(*map(frozenset, known)) if known else frozenset()
    queue = deque(sorted(known))
    scans = queries = 0
    cache = {}
    while queue:
        q = queue.popleft()
        qset = frozenset(q)
        for x in q:
            common = qset - {x}
            for y in sorted(active - qset):
                scans += 1
                other = tuple(sorted(common | {y}))
                if other not in known:
                    continue
                five = tuple(sorted(qset | {y}))
                all_q = tuple(combinations(five, 4))
                witnesses = [r for r in all_q if r != q and r != other]
                pair = frozenset((x, y))
                fires = any(r in known for r in witnesses)
                if not fires:
                    for r in witnesses:
                        if r not in cache:
                            cache[r] = cherries(r)
                            queries += 1
                        if pair not in cache[r]:
                            fires = True
                            break
                if fires:
                    for r in all_q:
                        if r not in known:
                            known.add(r)
                            queue.append(r)
    return known, {"active_taxa": len(active), "scans": scans, "table_queries": queries}


def synchronous_closure(taxa, seeds, cherries=caterpillar_cherries):
    """Independent reference: simultaneous rules on every five-set."""
    known = set(map(quartet, seeds))
    rounds = 0
    five_sets = tuple(combinations(sorted(taxa), 5))
    while True:
        new = set(known)
        for five in five_sets:
            all_q = tuple(combinations(five, 4))
            bs = [q for q in all_q if q in known]
            if len(bs) < 2 or len(bs) == 5:
                continue
            fires = len(bs) >= 3
            if not fires:
                pair = frozenset(set(five) - (set(bs[0]) & set(bs[1])))
                fires = any(pair not in cherries(q) for q in all_q if q not in known)
            if fires:
                new.update(all_q)
        if new == known:
            return known, rounds
        known = new
        rounds += 1


def solve(data):
    taxa = sorted(set(data["taxa"]))
    seeds = {quartet(q) for q in data["seeds"]}
    if any(not set(q) <= set(taxa) for q in seeds):
        raise ValueError("A seed contains an unlisted taxon")
    if "splits" in data:
        table = {}
        for row in data["splits"]:
            q = quartet(row["quartet"])
            p = frozenset(row["cherry"])
            if len(p) != 2 or not p <= set(q):
                raise ValueError("A cherry must be a pair within its quartet")
            table[q] = frozenset((p, frozenset(q) - p))
        cherries = table.__getitem__
    else:
        cherries = caterpillar_cherries
    result, stats = b_closure(seeds, cherries)
    blocks, merges = envelope(seeds)
    return {
        "closure": sorted(result),
        "initial_B_count": len(seeds),
        "final_B_count": len(result),
        **stats,
        "envelope": [{"taxa": sorted(a), "seed_weight": s} for a, s in blocks],
        "envelope_merges": merges,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    print(json.dumps(solve(json.loads(args.input.read_text())), indent=2))


if __name__ == "__main__":
    main()
