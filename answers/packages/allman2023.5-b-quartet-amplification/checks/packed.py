#!/usr/bin/env python3
"""Compute B-quartet closure with packed replacement masks.

By default, read the seeds in the input file. With the design option, interpret
the first k taxa as a full block and construct optimal additional seeds. Explicit
split tables must cover the nonseed rows on the active support and every row
queried by the seed construction.
"""

from argparse import ArgumentParser
from collections import defaultdict, deque
from itertools import combinations
import json
from pathlib import Path

from closure import quartet, caterpillar_cherries


def pieces(q):
    for j, x in enumerate(q):
        yield x, q[:j] + q[j+1:]


def packed_closure(seeds, cherries=caterpillar_cherries, width=64, trace=False):
    if type(width) is not int or width <= 0:
        raise ValueError("The block width must be a positive integer")
    seeds = tuple(dict.fromkeys(quartet(q) for q in seeds))
    active = tuple(sorted({x for q in seeds for x in q}))
    position = {x: divmod(i, width) for i, x in enumerate(active)}
    blocks = (len(active) + width - 1) // width
    rows = defaultdict(int)
    cut = defaultdict(int)
    queue = deque()
    known = set()

    def add(q):
        if q in known:
            return
        queue.append(q)
        known.add(q)
        for y, t in pieces(q):
            i, k = position[y]
            rows[t, i] |= 1 << k

    for q in seeds:
        add(q)
    queries = 0
    for q in combinations(active, 4):
        if q in known:
            continue
        resolved = cherries(q)
        queries += 1
        for y, t in pieces(q):
            i, k = position[y]
            for x in t:
                if frozenset((x, y)) not in resolved:
                    cut[x, t, i] |= 1 << k

    probes = reports = 0
    order = []
    while queue:
        q = queue.popleft()
        if trace:
            order.append(q)
        parts = dict(pieces(q))
        pending = []
        invalid = defaultdict(int)
        for x in q:
            i, k = position[x]
            invalid[i] |= 1 << k
        for i in range(blocks):
            words = {z: rows[t, i] for z, t in parts.items()}
            for x, trio in parts.items():
                probes += 1
                partners = words[x] & ~invalid[i]
                if not partners:
                    continue
                witness = 0
                for v in trio:
                    witness |= words[v] | cut[x, parts[v], i]
                fire = partners & witness
                for z in trio:
                    out = fire & ~words[z]
                    while out:
                        bit = out & -out
                        y = active[width * i + bit.bit_length() - 1]
                        pending.append(tuple(sorted((*parts[z], y))))
                        out ^= bit
        reports += len(pending)
        for p in pending:
            add(p)

    stats = {"active_taxa": len(active), "blocks": blocks, "probes": probes,
             "reports": reports, "table_queries": queries}
    if trace:
        stats["order"] = order
    return known, stats


def design(taxa, start=3, cherries=caterpillar_cherries):
    """Return the extra seed rows for a full starting block and the query count."""
    if len(set(taxa)) != len(taxa) or not 3 <= start <= len(taxa):
        raise ValueError("Expected distinct taxa and a starting size between 3 and n")
    a, c, d = taxa[:3]
    old = list(taxa[3:start])
    selected = []
    queries = 0
    for y in taxa[start:]:
        u = c
        for b in [d, *old]:
            q = quartet((a, y, u, b))
            queries += 1
            if frozenset((y, b)) in cherries(q):
                u = b
        selected.append(quartet((y, a, c, d if u == c else u)))
        old.insert(0, y)
    return selected, queries


def product_pass(taxa, known, cherries=caterpillar_cherries):
    """Apply one Boolean common-neighbor pass on the seed family."""
    slots = {x: i for i, x in enumerate(taxa)}
    graph = defaultdict(int)
    for q in known:
        for p in combinations(q, 2):
            a, b = sorted(set(q).difference(p))
            graph[p, a] |= 1 << slots[b]
            graph[p, b] |= 1 << slots[a]
    result = set(known)
    for q in combinations(sorted(taxa), 4):
        if q in result:
            continue
        resolved = cherries(q)
        for a, b in combinations(q, 2):
            if frozenset((a, b)) in resolved:
                continue
            p = tuple(x for x in q if x not in (a, b))
            if graph[p, a] & graph[p, b]:
                result.add(q)
                break
    return result


def solve(data, width=64, start=None):
    taxa = data["taxa"]
    if len(set(taxa)) != len(taxa):
        raise ValueError("Repeated taxon")
    if "splits" in data:
        table = {}
        for row in data["splits"]:
            q = quartet(row["quartet"])
            p = frozenset(row["cherry"])
            if q in table or not set(q) <= set(taxa) or len(p) != 2 or not p <= set(q):
                raise ValueError("Invalid or duplicate split row")
            table[q] = frozenset((p, frozenset(q) - p))

        def cherries(q):
            if q not in table:
                raise ValueError(f"Missing quartet split for {q}")
            return table[q]
    else:
        cherries = caterpillar_cherries
    info = {}
    if start is None:
        seeds = [quartet(q) for q in data["seeds"]]
        if any(not set(q) <= set(taxa) for q in seeds):
            raise ValueError("Unlisted seed taxon")
    else:
        extra, queries = design(taxa, start, cherries)
        seeds = list(combinations(sorted(taxa[:start]), 4)) + extra
        info = {"extra_seeds": extra, "design_queries": queries}
    known, stats = packed_closure(seeds, cherries, width)
    return {"closure": sorted(known), "initial_B_count": len(set(seeds)),
            "final_B_count": len(known), **stats, **info}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    parser.add_argument("--width", type=int, default=64)
    parser.add_argument("--design", metavar="K", type=int)
    args = parser.parse_args()
    print(json.dumps(solve(json.loads(args.path.read_text()), args.width, args.design), indent=2))
