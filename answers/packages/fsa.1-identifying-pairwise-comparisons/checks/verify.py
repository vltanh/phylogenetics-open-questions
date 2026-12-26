#!/usr/bin/env python3
"""Independent literal-alignment checks of reduction and certifier witnesses."""
from itertools import combinations
import random
import json
from certify import (certify, observations, pair, reduction, canonical_partition,
                     order_partition, greedy_certificate)

rng = random.Random(20261129)
graphs = canonical = arbitrary = merges = 0
for n in range(2, 5):
    all_edges = list(combinations(range(n), 2))
    for mask in range(1, 1 << len(all_edges)):
        edges = [e for k, e in enumerate(all_edges) if mask >> k & 1]
        x = reduction(n, edges)
        lengths, columns = x["lengths"], x["columns"]
        m = len(edges)
        assert len(columns) == 6 * m - 2
        assert sum(lengths) == 13 * m - 4
        assert len(lengths) == n + 2 * m
        assert len(x["guards"]) == 4 * m - 2
        assert all(len(c) in (2, 3) for c in columns)
        _, reach, _ = order_partition(lengths, columns)
        assert all(reach[i][j] or reach[j][i]
                   for i, j in combinations(range(len(columns)), 2))
        fixed = set(edges) | set(x["guards"])
        best = n
        for cmask in range(1 << n):
            cover = {v for v in range(n) if cmask >> v & 1}
            is_cover = all(a in cover or b in cover for a, b in edges)
            q = fixed | {pair(v, x["backbone"]) for v in cover}
            out = certify(lengths, q, observations(columns, q))
            assert out["identified"] == is_cover
            assert len(q) == 5 * m - 2 + len(cover)
            if is_cover:
                best = min(best, len(cover))
                assert canonical_partition(out["columns"]) == canonical_partition(columns)
            else:
                assert canonical_partition(out["columns"]) != canonical_partition(out["alternative"])
                merges += 1
            canonical += 1
        pairs = list(combinations(range(len(lengths)), 2))
        # Exhaust all actual query graphs for the smallest reduction; otherwise
        # sample arbitrary extras, missing guards and redundant negative queries.
        if n == 2:
            queries = [{e for i, e in enumerate(pairs) if qmask >> i & 1}
                       for qmask in range(1 << len(pairs))]
        else:
            queries = [{e for e in pairs if rng.randrange(8) < 6} for _ in range(24)]
            queries += [(fixed | set(pairs)) - {e} for e in fixed]
        for q in queries:
            out = certify(lengths, q, observations(columns, q))
            projected = {v for v in range(n) if pair(v, x["backbone"]) in q}
            feasible = fixed <= q and all(a in projected or b in projected for a, b in edges)
            assert out["identified"] == feasible
            if feasible:
                assert len(q) >= x["offset"] + len(projected)
                assert len(q) >= x["offset"] + best
            arbitrary += 1
        greedy = greedy_certificate(lengths, json.loads(json.dumps(columns)))
        assert greedy["count"] >= x["offset"] + best
        graphs += 1

# Two different uncertainty modes, plus observations that have no completion.
x = certify([1, 1, 1], [(0, 1), (1, 2)], [])
assert not x["identified"]
assert canonical_partition(x["columns"]) != canonical_partition(x["alternative"])
x = certify([2, 1], [(0, 1)], [((0, 0), (1, 0))])
assert x["identified"]
for invalid in ([[]], [[[0, 0]], []], [[[False, 0]]], [[[0, 0.0]]]):
    try:
        greedy_certificate([1], invalid)
    except ValueError:
        pass
    else:
        raise AssertionError("Invalid column accepted")
assert greedy_certificate([0, 0], [])["count"] == 0
for lengths, q, matches in [
    ([1, 1], [(0, 1.0)], []),
    ([1, 1], [(0, 1)], [((False, 0), (1, 0))]),
    ([2, 2], [(0, 1)], [((0, 0), (1, 1)), ((0, 1), (1, 0))]),
    ([1, 1, 1], [(0, 1), (1, 2), (0, 2)], [((0, 0), (1, 0)), ((1, 0), (2, 0))]),
]:
    try:
        certify(lengths, q, matches)
    except ValueError:
        pass
    else:
        raise AssertionError("Inconsistent observations accepted")

print(f"PASS {graphs} literal graph reductions; {canonical} cover subsets; "
      f"{arbitrary} arbitrary actual query graphs; {merges} ambiguity witnesses")
