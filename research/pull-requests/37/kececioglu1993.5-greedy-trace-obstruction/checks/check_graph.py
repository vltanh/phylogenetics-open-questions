#!/usr/bin/env python3
"""Independent literal-graph checks for the greedy trace counterexample.

The graph, consumed columns, and edge scores are implemented directly.  The
loss formula in the Lean definitions is checked against those edge sums; it
is not used to select a minimum.  All legal frontier columns are enumerated
for n = 10,...,14 while at least ten singleton characters remain.  Arbitrary
continuations of the final nine-singleton suffix are optimized exactly.

Run with Python 3.10+; no optional dependencies.  This is finite evidence,
not a replacement for the proof and not a Lean compilation check.
"""

from __future__ import annotations

from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from math import comb
from pathlib import Path


Node = tuple[str, int]
Edge = tuple[Node, Node, int]


def graph(n: int) -> tuple[Edge, ...]:
    singleton = [("X", i) for i in range(n)]
    clique = [(a, b, n) for a, b in combinations(singleton, 2)]
    matching = [(a, ("Y", a[1] % 2), 3 * n + a[1] + 1)
                for a in singleton]
    return tuple(clique + matching)


def alive(remaining: frozenset[int], next_y: int) -> frozenset[Node]:
    return frozenset(("X", i) for i in remaining) | frozenset(
        ("Y", j) for j in range(next_y, 2))


def legal_columns(remaining: frozenset[int], next_y: int):
    frontier = sorted(("X", i) for i in remaining)
    if next_y < 2:
        frontier.append(("Y", next_y))
    for mask in range(1, 1 << len(frontier)):
        yield frozenset(v for j, v in enumerate(frontier) if mask >> j & 1)


def direct_loss(edges: tuple[Edge, ...], live: frozenset[Node],
                column: frozenset[Node]) -> int:
    return sum(w for u, v, w in edges if u in live and v in live
               and ((u in column) != (v in column)))


def direct_gain(edges: tuple[Edge, ...], column: frozenset[Node]) -> int:
    return sum(w for u, v, w in edges if u in column and v in column)


def formula_loss(n: int, remaining: frozenset[int], next_y: int,
                 column: frozenset[Node]) -> int:
    selected = frozenset(i for kind, i in column if kind == "X")
    take_y = ("Y", next_y) in column
    early = frozenset(i for i in remaining if i % 2 == 0)
    late = frozenset(i for i in remaining if i % 2 == 1)
    if next_y == 0:
        lost = (early - selected) | (late & selected) if take_y else selected
    elif next_y == 1:
        lost = late - selected if take_y else late & selected
    else:
        lost = frozenset()
    return (n * len(selected) * (len(remaining) - len(selected))
            + sum(3 * n + i + 1 for i in lost))


def frontier_connected(edges: tuple[Edge, ...], remaining: frozenset[int]) -> bool:
    frontier = frozenset(("X", i) for i in remaining) | {("Y", 0)}
    reached = {next(iter(frontier))}
    while True:
        old_size = len(reached)
        for u, v, _ in edges:
            if u in frontier and v in frontier:
                if u in reached:
                    reached.add(v)
                if v in reached:
                    reached.add(u)
        if len(reached) == old_size:
            return reached == frontier


def check_instance(n: int) -> dict:
    edges = graph(n)
    assert len(edges) == comb(n, 2) + n
    sequence_pairs = Counter(tuple(sorted((u if u[0] == "X" else ("Y", 0),
                                            v if v[0] == "X" else ("Y", 0))))
                             for u, v, _ in edges)
    assert max(sequence_pairs.values()) == 1
    assert min(w for _, _, w in edges) == n
    assert max(w for _, _, w in edges) == 4 * n

    columns_checked = 0
    states = []
    for k in range(n - 9):
        remaining = frozenset(range(k, n))
        live = alive(remaining, 0)
        assert frontier_connected(edges, remaining)
        best = None
        winners = []
        for column in legal_columns(remaining, 0):
            cost = direct_loss(edges, live, column)
            assert cost == formula_loss(n, remaining, 0, column)
            columns_checked += 1
            if best is None or cost < best:
                best, winners = cost, [column]
            elif cost == best:
                winners.append(column)
        assert winners == [frozenset({("X", k)})], (n, k, best, winners)
        assert direct_gain(edges, winners[0]) == 0
        assert best == n * (n - k - 1) + 3 * n + k + 1
        states.append({"first_remaining": k, "remaining_count": n - k,
                       "unique_minimum_loss": best})

    # A direct feasible alignment: all singleton characters with Y0, then Y1.
    clique_column = frozenset(("X", i) for i in range(n)) | {("Y", 0)}
    feasible_score = direct_gain(edges, clique_column)
    assert feasible_score >= n * comb(n, 2)

    # Optimize every legal tail alignment, without assuming any greedy choices.
    tail = tuple(range(n - 9, n))
    tail_columns = 0

    @lru_cache(None)
    def maximum_tail(mask: int, next_y: int) -> int:
        nonlocal tail_columns
        if not mask and next_y == 2:
            return 0
        remaining = frozenset(tail[j] for j in range(9) if mask >> j & 1)
        live = alive(remaining, next_y)
        result = 0
        for column in legal_columns(remaining, next_y):
            tail_columns += 1
            assert direct_loss(edges, live, column) == formula_loss(
                n, remaining, next_y, column)
            next_mask = mask
            for j, i in enumerate(tail):
                if ("X", i) in column:
                    next_mask &= ~(1 << j)
            consumed_y = int(("Y", next_y) in column)
            score = direct_gain(edges, column)
            score += maximum_tail(next_mask, next_y + consumed_y)
            result = max(result, score)
        return result

    optimum_tail = maximum_tail((1 << 9) - 1, 0)
    tail_edge_budget = n * comb(9, 2) + sum(3 * n + i + 1 for i in tail)
    assert optimum_tail <= tail_edge_budget <= 72 * n
    return {
        "n": n,
        "forced_suffixes": states,
        "frontier_columns_checked": columns_checked,
        "all_frontiers_connected": True,
        "feasible_alignment_score": feasible_score,
        "clique_lower_bound": n * comb(n, 2),
        "maximum_arbitrary_tail_score": optimum_tail,
        "tail_edge_budget": tail_edge_budget,
        "claimed_tail_bound": 72 * n,
        "tail_states_optimized": maximum_tail.cache_info().currsize,
        "tail_columns_checked": tail_columns,
    }


def check_rectangle() -> int:
    count = 0
    for p in range(5, 51):
        for q in (p - 1, p, p + 1):
            if q < 5:
                continue
            for s in range(p + 1):
                for t in range(q + 1):
                    value = (s + t) * (p + q - s - t) + 3 * (p - s + t)
                    assert value >= 3 * min(p, q) > p + q + 3
                    count += 1
    return count


def main() -> None:
    instances = [check_instance(n) for n in range(10, 15)]
    result = {
        "method": "literal weighted edges and exhaustive legal-column enumeration",
        "instances": instances,
        "forced_suffixes_checked": sum(len(x["forced_suffixes"]) for x in instances),
        "frontier_columns_checked": sum(x["frontier_columns_checked"] for x in instances),
        "tail_columns_checked": sum(x["tail_columns_checked"] for x in instances),
        "rectangle_integer_points_checked": check_rectangle(),
        "lean_compiled": False,
        "palomar_run": False,
    }
    output = Path(__file__).with_name("graph_checks.json")
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "instances"}, indent=2))
    print(f"Detailed results: {output.name}")


if __name__ == "__main__":
    main()
