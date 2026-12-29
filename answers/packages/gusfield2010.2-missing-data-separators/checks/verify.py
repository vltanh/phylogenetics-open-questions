#!/usr/bin/env python3
"""Independent checks using literal partial matrices and graph searches.

Compute literal co-observation edges and test reachability after vertex deletions.
"""
from itertools import combinations, product
import argparse
import random
from pathlib import Path
import subprocess

from separators import separators


def instance(n):
    # Each branch contributes adjacent columns after s and t.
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


def minimal_separator(adjacency, deleted, s=(0, 0), t=(1, 0)):
    return (s not in deleted and t not in deleted
            and not reachable(adjacency, s, t, deleted)
            and all(reachable(adjacency, s, t, deleted - {v}) for v in deleted))


def choices(n):
    return {frozenset((2 + 2 * i + b, 0) for i, b in enumerate(bits))
            for bits in product((0, 1), repeat=n)}


def crossing(adjacency, s, t):
    return any(not reachable(adjacency, x, y, s) for x, y in combinations(t - s, 2))


def covered(adjacency, m, family):
    return all(any((c, 0) not in s and (c, 1) not in s
                   and not reachable(adjacency, (c, 0), (c, 1), s)
                   for s in family) for c in range(m))


def verify():
    for n in range(11):
        rows = instance(n)
        m = 2 * n + 2
        adjacency = graph(rows)
        assert len(rows) == 5 * n + 2
        assert len({tuple(row) for row in rows}) == len(rows)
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
            if n:
                assert minimal_separator(adjacency, deleted, (0, 0), (0, 1))
                gate = frozenset({(0, 0)})
                assert minimal_separator(adjacency, gate, (1, 0), (1, 1))
                assert not crossing(adjacency, deleted, gate)
                assert not crossing(adjacency, gate, deleted)
                assert covered(adjacency, m, [deleted, gate])
                assert not covered(adjacency, m, [deleted])
                assert not covered(adjacency, m, [gate])
        if n <= 5:
            count = sum(crossing(adjacency, s, t) for s in expected for t in expected)
            assert count + 2 * 3**n == 4**n + 2**n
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

            assert actual == expected
            if n:
                available = sorted(set(adjacency) - {(0, 0), (0, 1)})
                mono = set()
                for mask in range(1 << len(available)):
                    cut = frozenset(v for j, v in enumerate(available) if mask & (1 << j))
                    if minimal_separator(adjacency, cut, (0, 0), (0, 1)):
                        mono.add(cut)
                assert mono == expected | {frozenset({(1, 0)})}
                assert mono <= separators(rows)


def brute(rows):
    """Try each legal subset against all endpoint pairs in the literal graph."""
    m = len(rows[0])
    adj = graph(rows)
    options = [[None] + [v for v in adj if v[0] == c] for c in range(m)]
    results = set()
    for selection in product(*options):
        cut = frozenset(v for v in selection if v is not None)
        if len(cut) == m:
            continue
        if any(minimal_separator(adj, cut, s, t) for s, t in combinations(set(adj) - cut, 2)):
            results.add(cut)
    return results


def compare(rows):
    expected = brute(rows)
    observed = separators(rows)
    assert observed == expected, (rows, observed, expected)
    for k in range(len(rows[0])-1):
        assert separators(rows, k) == {s for s in expected if len(s) <= k}


def general():
    for n, m in [(1, 1), (3, 2), (2, 3), (3, 3)]:
        for entries in product((None, 0, 1), repeat=n*m):
            compare([entries[r*m:(r+1)*m] for r in range(n)])
    rng = random.Random(3710)
    for _ in range(180):
        n, m = rng.randint(1, 6), rng.randint(1, 5)
        compare([[rng.choice([None, None, 0, 4, 9]) for _ in range(m)] for _ in range(n)])
    for bad in [[], [[]], [[1], [1, 2]], [[-1]], [[False]]]:
        try:
            separators(bad)
        except ValueError:
            continue
        raise AssertionError(bad)


def check_lean():
    expected = []
    for n in range(5):
        for row in instance(n):
            expected.append("".join("?" if x is None else str(x) for x in row))
            expected.append(expected[-1].replace("?", "0"))
        for i in range(n):
            expected.append(".." + "".join(".X" if j <= i else "X." for j in range(n)))
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "scripts/RunMatrix.lean"]
    lines = subprocess.check_output(cmd, text=True, cwd=Path(__file__).resolve().parents[1]/"lean")
    assert lines.splitlines() == expected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    verify()
    print("PASS literal matrices, star fibres, branch separators, covers and crossing counts")
    general()
    print("PASS column-based enumeration against brute-force deletion tests")
    if args.lean:
        check_lean()
        print("PASS Lean matrix, filled rows and branch choices")
