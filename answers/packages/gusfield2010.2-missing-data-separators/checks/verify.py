#!/usr/bin/env python3
"""Independent checks using literal partial matrices and graph searches.

No Lean compilation is attempted. Exhaustive finite checks are evidence, not the
proof of the result for arbitrary n.
"""
from itertools import combinations, product
import json


def instance(n):
    # Columns: s, t, a_0, b_0, ..., a_(n-1), b_(n-1).
    m = 2 * n + 2
    rows = []
    for i in range(n):
        a, b = 2 + 2 * i, 3 + 2 * i
        for x, y in [(0, a), (a, b), (b, 1)]:
            row = [None] * m
            row[x] = row[y] = 0
            rows.append(row)
    for c in range(m):
        row = [None] * m
        row[c], row[1 if c == 0 else 0] = 1, 0
        rows.append(row)
    return rows


def graph(rows):
    vertices = {(c, b) for row in rows for c, b in enumerate(row) if b is not None}
    adjacency = {v: set() for v in vertices}
    for row in rows:
        observed = [(c, b) for c, b in enumerate(row) if b is not None]
        for u, v in combinations(observed, 2):
            adjacency[u].add(v)
            adjacency[v].add(u)
    return adjacency


def reachable(adjacency, source, target, deleted=frozenset()):
    if source in deleted or target in deleted:
        return False
    seen, stack = {source}, [source]
    while stack:
        v = stack.pop()
        for w in adjacency[v] - seen - deleted:
            seen.add(w)
            stack.append(w)
    return target in seen


def minimal_separator(adjacency, deleted):
    s, t = (0, 0), (1, 0)
    return (not reachable(adjacency, s, t, deleted)
            and all(reachable(adjacency, s, t, deleted - {v}) for v in deleted))


def choices(n):
    return {frozenset((2 + 2 * i + b, 0) for i, b in enumerate(bits))
            for bits in product((0, 1), repeat=n)}


def verify():
    subsets_checked = 0
    chosen_sets_checked = 0
    for n in range(11):
        rows = instance(n)
        m = 2 * n + 2
        adjacency = graph(rows)
        assert len(rows) == 5 * n + 2
        assert all(sum(b is not None for b in row) == 2 for row in rows)
        assert set(adjacency) == set(product(range(m), (0, 1)))
        # Each character's one-state is private to a single distinct taxon.
        completed = [[0 if b is None else b for b in row] for row in rows]
        one_supports = [{r for r, row in enumerate(completed) if row[c] == 1}
                        for c in range(m)]
        assert all(len(s) == 1 for s in one_supports)
        assert all(not (a & b) for a, b in combinations(one_supports, 2))
        # Literally test convexity on the completed star, including the centre.
        centre = len(rows)
        star = {r: {centre} for r in range(len(rows))}
        star[centre] = set(range(len(rows)))
        values = completed + [[0] * m]
        for c in range(m):
            for b in (0, 1):
                fiber = {v for v in star if values[v][c] == b}
                assert fiber
                root = next(iter(fiber))
                assert all(reachable(star, root, v, set(star) - fiber) for v in fiber)
        if n:
            assert all(reachable(adjacency, (0, 0), v) for v in adjacency)
        expected = choices(n)
        assert len(expected) == 2 ** n
        for deleted in expected:
            assert len(deleted) == n
            assert len({c for c, _ in deleted}) == n
            assert minimal_separator(adjacency, deleted)
            chosen_sets_checked += 1
        if n <= 3:
            available = sorted(set(adjacency) - {(0, 0), (1, 0)})
            actual = set()
            for mask in range(1 << len(available)):
                deleted = frozenset(v for j, v in enumerate(available) if mask & (1 << j))
                hit = all((2 + 2 * i, 0) in deleted or (3 + 2 * i, 0) in deleted
                          for i in range(n))
                assert (not reachable(adjacency, (0, 0), (1, 0), deleted)) == hit
                if minimal_separator(adjacency, deleted):
                    actual.add(deleted)
                subsets_checked += 1
            assert actual == expected
    return {
        "status": "passed",
        "matrix_sizes_n": [0, 10],
        "exhaustive_arbitrary_deleted_sets": subsets_checked,
        "constructed_minimal_separators": chosen_sets_checked,
        "exhaustive_classification_n": [0, 3],
        "lean_compilation": "not run",
        "method": "literal matrix co-observation, BFS vertex deletion, explicit star fibres",
    }


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
