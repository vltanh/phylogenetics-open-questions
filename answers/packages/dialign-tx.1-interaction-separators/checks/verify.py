#!/usr/bin/env python3
"""Exhaustive score checks independent of separator states and local constraints."""

from collections import defaultdict, deque
from itertools import combinations
from random import Random

from solver import ConstraintGraph, Fragment, solve, solve_banded


def consistent(fragments, selection):
    chosen = [fragments[i] for i in selection]
    for f, g in combinations(chosen, 2):
        if (f.left, f.right) != (g.left, g.right):
            continue
        for start in ("start_left", "start_right"):
            a, b = getattr(f, start), getattr(g, start)
            if max(a, b) < min(a + f.length, b + g.length):
                return False

    roots = {}

    def root(v):
        roots.setdefault(v, v)
        while roots[v] != v:
            v = roots[v]
        return v

    for f in chosen:
        for offset in range(f.length):
            u = (f.left, f.start_left + offset)
            v = (f.right, f.start_right + offset)
            roots[root(u)] = root(v)

    rows = defaultdict(list)
    for row, position in roots:
        rows[row].append(position)
    after = {root(v): set() for v in roots}
    for row, positions in rows.items():
        ordered = [root((row, p)) for p in sorted(positions)]
        for u, v in zip(ordered, ordered[1:]):
            after[u].add(v)
    indegree = {v: 0 for v in after}
    for edges in after.values():
        for v in edges:
            indegree[v] += 1
    ready = deque(v for v in indegree if indegree[v] == 0)
    count = 0
    while ready:
        count += 1
        for v in after[ready.popleft()]:
            indegree[v] -= 1
            if indegree[v] == 0:
                ready.append(v)
    return count == len(indegree)


def weight(fragments, subset):
    return sum(fragments[i].weight for i in subset)


def optimum(fragments):
    return max(weight(fragments, subset)
               for k in range(len(fragments) + 1)
               for subset in combinations(range(len(fragments)), k)
               if consistent(fragments, subset))


def check_bands(fragments, shifts=None):
    graph = ConstraintGraph(fragments)
    bags, d, intervals = graph.band_path(shifts)
    for _, scope in graph.constraints:
        assert any(set(scope) <= bag for bag in bags)
    for v in intervals:
        locations = [i for i, bag in enumerate(bags) if v in bag]
        assert locations == list(range(locations[0], locations[-1] + 1))
    endpoint_times = {time for bounds in intervals.values() for time in bounds}
    concurrency = max((sum(v[0] == 1 and low <= t <= high
                           for v, (low, high) in intervals.items())
                       for t in endpoint_times), default=0)
    assert max(map(len, bags)) <= len(graph.rows) * (d + 2) + concurrency
    value, result = solve(graph, bags, tuple(range(-1, len(bags) - 1)))
    assert weight(fragments, result) == value and consistent(fragments, result)
    return value, max(map(len, bags))


def check_witnesses():
    fragments = (
        Fragment(0, 1, 0, 1, 1, 3),  # A0 = B1
        Fragment(1, 2, 0, 1, 1, 2),  # B0 = C1
        Fragment(0, 2, 1, 0, 1, 2),  # A1 = C0
        Fragment(1, 3, 0, 1, 1, 2),  # B0 = D1
        Fragment(0, 3, 1, 0, 1, 2),  # A1 = D0
    )
    assert all(consistent(fragments, pair) for pair in combinations(range(5), 2))
    greedy = []
    for i in range(5):
        if consistent(fragments, greedy + [i]):
            greedy.append(i)
    assert weight(fragments, greedy) == 7
    assert check_bands(fragments)[0] == optimum(fragments) == 8

    # Both fragments fit one common pair alignment. Their spans still overlap,
    # which the source objective forbids on a single pair of rows.
    overlap = (Fragment(0, 1, 0, 0, 2, 6), Fragment(0, 1, 1, 1, 2, 9))
    assert optimum(overlap) == check_bands(overlap)[0] == 9

    # Two children share an ordered separator of two residues of one row.
    branch = (Fragment(0, 1, 0, 1, 1, 4), Fragment(0, 2, 1, 0, 1, 5))
    center = frozenset({(0, 0, 0), (0, 0, 1)})
    first = frozenset({(0, 0, 0), (0, 1, 1), (1, 0, 0)})
    second = frozenset({(0, 0, 1), (0, 2, 0), (1, 1, 0)})
    assert solve(ConstraintGraph(branch), (center, first, second), (-1, 0, 0)) == (9, (0, 1))
    print("higher-order conflict, same-pair overlap, and a branching decomposition passed")


def check_random():
    rng = Random(86137)
    for _ in range(120):
        n = rng.choice((2, 3))
        shifts = {row: rng.randint(-5, 5) for row in range(n)}
        fragments = []
        for _ in range(rng.randrange(8)):
            left, right = sorted(rng.sample(range(n), 2))
            a = rng.randint(1, 5)
            b = a + rng.randint(-1, 1)
            fragments.append(Fragment(left, right, a + 5 - shifts[left],
                                      b + 5 - shifts[right], rng.randint(1, 2),
                                      rng.randint(0, 9)))
        fragments = tuple(fragments)
        assert check_bands(fragments, shifts)[0] == optimum(fragments)
    print("120 seeded sparse libraries agree with exhaustive subset search")


def check_long_coordinates():
    fragments = tuple(Fragment(0, 1, i * 10**12, 3 + i * 10**12, 2, 1)
                      for i in range(80))
    value, width = check_bands(fragments, {1: -3})
    assert value == 80 and width == 5
    assert solve_banded(()) == (0, ())
    print("80 fragments at trillion-spaced coordinates, maximum bag size 5")


if __name__ == "__main__":
    check_witnesses()
    check_random()
    check_long_coordinates()
