#!/usr/bin/env python3
"""Independent exact checks against the literal raw alignment optimization.

The oracle enumerates feasible ancestral rows and counts runs after removing
parent-absent sites. It does not use the MRP gap labels to find its optimum.
"""
from itertools import product
from fractions import Fraction
import json
from pathlib import Path
import random

from compressed import solve, binary_gaps


def score_edge(parent: int, child: int, m: int) -> int:
    assert child & ~parent == 0
    count, active = 0, False
    for k in range(m):
        if parent >> k & 1:
            missing = not (child >> k & 1)
            count += missing and not active
            active = missing
    return count


def oracle(tree, rows):
    m, all_present = len(rows[0]), (1 << len(rows[0])) - 1
    children, observed, required = [], [], []

    def visit(t):
        if isinstance(t, int):
            ch = None
            mask = sum(int(a) << k for k, a in enumerate(rows[t]))
            given = mask
        else:
            a, b = visit(t[0]), visit(t[1])
            ch, given, mask = (a, b), None, required[a] | required[b]
        v = len(children)
        children.append(ch)
        observed.append(given)
        required.append(mask)
        return v

    root = visit(tree)
    parents = [None] * len(children)
    for p, ch in enumerate(children):
        if ch:
            for v in ch:
                parents[v] = p
    H = [None] * len(children)
    H[root] = all_present
    best, histories, visited = None, set(), 0

    def enumerate_histories(v, subtotal):
        nonlocal best, histories, visited
        if v < 0:
            visited += 1
            if best is None or subtotal < best:
                best, histories = subtotal, {tuple(H)}
            elif subtotal == best:
                histories.add(tuple(H))
            return
        p = H[parents[v]]
        if observed[v] is not None:
            values = [observed[v]]
        else:
            free = p & ~required[v]
            values, subset = [], free
            while True:
                values.append(required[v] | subset)
                if subset == 0:
                    break
                subset = (subset - 1) & free
        for value in values:
            if value & ~p:
                continue
            H[v] = value
            enumerate_histories(v - 1, subtotal + score_edge(p, value, m))

    enumerate_histories(root - 1, 0)
    return best, histories, visited


def path_masks(adj):
    terminal = len(adj) - 1
    answer = set()

    def walk(v, bits):
        if v == terminal:
            answer.add(bits)
        else:
            for w in adj[v]:
                walk(w, bits | ((1 << (w - 1)) if w != terminal else 0))
    walk(0, 0)
    return answer


def bits_of(mask, m):
    return tuple(bool(mask >> k & 1) for k in range(m))


def mask_of(bits):
    return sum(int(x) << k for k, x in enumerate(bits))


stats = dict(instances=0, feasible_raw_extensions=0, optimal_raw_extensions=0,
             graph_rows=0, inflated_instances=0, negative_inputs=0)


def check(tree, rows, check_bijection=True):
    n, m = len(rows), len(rows[0])
    r = solve(tree, m, [binary_gaps(row) for row in rows])
    best, H, visited = oracle(tree, rows)
    stats["instances"] += 1
    stats["feasible_raw_extensions"] += visited
    stats["optimal_raw_extensions"] += len(H)
    columns = list(zip(*rows))
    augmented = [(True,) * n] + columns + [(True,) * n]
    b = sum(x != y for x, y in zip(augmented, augmented[1:]))
    assert r.blocks.q <= b + 1
    for v, adj in enumerate(r.graphs):
        assert all(x < y for x, targets in enumerate(adj) for y in targets)
        assert all(len(targets) == len(set(targets)) for targets in adj)
        assert sum(map(len, adj)) <= max(1, 3 * r.blocks.q)
        masks = path_masks(adj)
        expanded = {mask_of(r.blocks.expand_row(bits_of(mask, r.blocks.q))) for mask in masks}
        expected = {h[v] for h in H}
        assert expanded == expected, (tree, rows, v, expanded, expected)
        summary = r.path_summary(v)
        assert summary["number_of_rows"] == len(masks)
        assert summary["min_length"] == min(mask.bit_count() for mask in expanded)
        assert summary["max_length"] == max(mask.bit_count() for mask in expanded)
        for k, p in enumerate(summary["uniform_row_presence"]):
            assert p == Fraction(sum(mask >> k & 1 for mask in masks), len(masks))
        unranked = {tuple(r.unrank_row_gaps(v, rank)) for rank in range(len(masks))}
        assert unranked == {tuple(binary_gaps(bits_of(mask, m))) for mask in expected}
        stats["graph_rows"] += len(masks)
    if check_bijection:
        # The oracle is rerun on the contracted columns, independently of labels.
        collapsed_rows = [tuple(row[i - 1] for i in r.blocks.cuts[:-1]) for row in rows]
        compressed_best, K, _ = oracle(tree, collapsed_rows)
        expanded_K = {tuple(mask_of(r.blocks.expand_row(bits_of(value, r.blocks.q)))
                            for value in k) for k in K}
        assert best == compressed_best and expanded_K == H
        for h in H:
            for value in h:
                for a, z in zip(r.blocks.cuts, r.blocks.cuts[1:]):
                    assert all(bool(value >> (k - 1) & 1) == bool(value >> (a - 1) & 1)
                               for k in range(a, z))
    return r, H


def run():
    suites = [((0, (1, 2)), 3, 4), (((0, 1), (2, 3)), 4, 3),
              ((0, (1, (2, 3))), 4, 3), ((0, (1, (2, (3, 4)))), 5, 2)]
    for tree, n, max_m in suites:
        for m in range(max_m + 1):
            for columns in product(range(1, 1 << n), repeat=m):
                rows = [tuple(bool(col >> t & 1) for col in columns) for t in range(n)]
                check(tree, rows)
    rng = random.Random(20261130)
    for tree, n, _ in suites:
        for _ in range(40):
            cols = [rng.randrange(1, 1 << n) for _ in range(3)]
            widths = [rng.randrange(1, 4) for _ in cols]
            rows = [tuple(bool(col >> t & 1) for col, width in zip(cols, widths)
                          for _ in range(width)) for t in range(n)]
            check(tree, rows)
            stats["inflated_instances"] += 1
    # Published example: 16 full solutions, four x rows, nine y rows.
    gaps = [[], [(2, 2), (6, 6), (9, 10)], [(2, 3), (5, 7), (10, 11)],
            [(1, 3), (5, 8), (10, 11)]]
    rows = [tuple(not any(i <= k <= j for i, j in row) for k in range(1, 12))
            for row in gaps]
    r, H = check((0, (1, (2, 3))), rows)
    assert len(H) == 16
    assert r.path_summary(4)["number_of_rows"] == 9
    assert r.path_summary(5)["number_of_rows"] == 4
    # Huge-coordinate and deep-tree tests exercise the representation itself.
    huge = 10 ** 100
    long = solve((0, (1, 2)), huge, [[], [(2, huge - 1)], [(2, huge - 2)]])
    assert long.blocks.q == 4
    assert len(long.graphs[long.root]) == 6
    deep = 0
    for k in range(1, 2000):
        deep = (deep, k)
    d = solve(deep, huge, [[] for _ in range(2000)])
    assert d.blocks.q == 1 and len(d.graphs) == 3999
    for tree, m, bad in [((0, 1), 2, [[(1, 2)], [(1, 2)]]),
                         ((0, 1), 3, [[(1, 1), (2, 2)], []]),
                         ((0, 0), 3, [[], []])]:
        try:
            solve(tree, m, bad)
        except ValueError:
            stats["negative_inputs"] += 1
        else:
            raise AssertionError("invalid input was accepted")
    stats["huge_coordinate_digits"] = 101
    stats["deep_tree_leaves"] = 2000
    output = dict(status="passed", checks=stats,
                  scope="Exact finite support and cost checks; not a Lean kernel check.")
    print(json.dumps(output, indent=2))
    (Path(__file__).parent / "verification-results.json").write_text(json.dumps(output, indent=2) + "\n")


if __name__ == "__main__":
    run()
