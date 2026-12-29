"""Test the greedy trace bounds by direct edge enumeration."""

from __future__ import annotations

import json
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb

Node = tuple[str, int]
Edge = tuple[Node, Node, int]


def graph(n: int) -> tuple[Edge, ...]:
    singleton = [("X", i) for i in range(n)]
    clique = [(a, b, n) for a, b in combinations(singleton, 2)]
    matching = [(a, ("Y", a[1] % 2), 3 * n + a[1] + 1) for a in singleton]
    return tuple(clique + matching)


def alive(remaining: frozenset[int], next_y: int) -> frozenset[Node]:
    return frozenset(("X", i) for i in remaining) | frozenset(
        ("Y", j) for j in range(next_y, 2)
    )


def legal_columns(remaining: frozenset[int], next_y: int):
    frontier = sorted(("X", i) for i in remaining)
    if next_y < 2:
        frontier.append(("Y", next_y))
    for mask in range(1, 1 << len(frontier)):
        yield frozenset(v for j, v in enumerate(frontier) if mask >> j & 1)


def direct_loss(
    edges: tuple[Edge, ...], live: frozenset[Node], column: frozenset[Node]
) -> int:
    return sum(
        w
        for u, v, w in edges
        if u in live and v in live and ((u in column) != (v in column))
    )


def direct_gain(edges: tuple[Edge, ...], column: frozenset[Node]) -> int:
    return sum(w for u, v, w in edges if u in column and v in column)


def formula_loss(
    n: int, remaining: frozenset[int], next_y: int, column: frozenset[Node]
) -> int:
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
    return n * len(selected) * (len(remaining) - len(selected)) + sum(
        3 * n + i + 1 for i in lost
    )


def frontier_connected(
    edges: tuple[Edge, ...], remaining: frozenset[int], right: int
) -> bool:
    frontier = frozenset(("X", i) for i in remaining) | {("Y", right)}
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


def direct_optimum(n: int, edges: tuple[Edge, ...], size: int) -> tuple[int, int]:
    """Optimize over all legal columns at every reachable suffix state."""
    tail = tuple(range(n - size, n))
    tail_columns = 0

    @lru_cache(None)
    def maximum_tail(mask: int, next_y: int) -> int:
        nonlocal tail_columns
        if not mask and next_y == 2:
            return 0
        remaining = frozenset(tail[j] for j in range(len(tail)) if mask >> j & 1)
        live = alive(remaining, next_y)
        result = 0
        for column in legal_columns(remaining, next_y):
            tail_columns += 1
            assert direct_loss(edges, live, column) == formula_loss(
                n, remaining, next_y, column
            )
            next_mask = mask
            for j, i in enumerate(tail):
                if ("X", i) in column:
                    next_mask &= ~(1 << j)
            consumed_y = int(("Y", next_y) in column)
            score = direct_gain(edges, column)
            score += maximum_tail(next_mask, next_y + consumed_y)
            result = max(result, score)
        return result

    return maximum_tail((1 << size) - 1, 0), tail_columns


def joint_best(n: int, size: int, edges: tuple[Edge, ...]) -> int:
    x = frozenset(("X", i) for i in range(n - size, n))
    score = max(direct_gain(edges, x | {("Y", b)}) for b in (0, 1))
    h = (size + 1) // 2
    assert score == n * comb(size, 2) + h * (4 * n + 1 - h)
    return score


def greedy_witness(n: int, edges: tuple[Edge, ...]) -> int:
    ranks = {("X", i): i if i < n - 5 else n - 5 + i % 2 for i in range(n)}
    ranks[("Y", 0)] = n - 5
    ranks[("Y", 1)] = n - 4
    assert ranks[("Y", 0)] < ranks[("Y", 1)]
    return sum(w for u, v, w in edges if ranks[u] == ranks[v])


def enumerate_ends(
    n: int, edges: tuple[Edge, ...], k: int, right: int
) -> tuple[int, int]:
    R = frozenset(range(k, n))
    live = alive(R, 0)
    assert frontier_connected(edges, R, right)
    X = frozenset(("X", i) for i in R)
    frontier = sorted(X) + [("Y", right)]
    costs = {}
    for mask in range(1, 1 << len(frontier)):
        c = frozenset(u for j, u in enumerate(frontier) if (mask >> j) & 1)
        cost = direct_loss(edges, live, c)
        flipped = (X - c) | {("Y", 0)} if ("Y", 1) in c else c
        assert cost == formula_loss(n, R, 0, flipped)
        costs[c] = cost
    best = min(costs.values())
    winners = [c for c, z in costs.items() if z == best]
    if len(R) > 5:
        assert winners == [frozenset({("X", k)})]
        assert best == n * (n - k - 1) + 3 * n + k + 1
        assert direct_gain(edges, winners[0]) == 0
        return len(costs), 0
    assert winners == [
        frozenset(("X", i) for i in R if i % 2 == right) | {("Y", right)}
    ]
    assert best == 6 * n
    rest = live - winners[0]
    assert frontier_connected(
        edges, frozenset(i for t, i in rest if t == "X"), 1 - right
    )
    possible = sorted(rest)
    zero = [
        column
        for mask in range(1, 1 << len(possible))
        if (column := frozenset(u for j, u in enumerate(possible) if mask >> j & 1))
        and direct_loss(edges, rest, column) == 0
    ]
    assert zero == [rest]
    assert direct_gain(edges, winners[0]) + direct_gain(edges, rest) == 24 * n - 10
    return len(costs), len(zero)


def check_instance(n: int) -> dict:
    edges = graph(n)
    assert len(edges) == comb(n, 2) + n
    sequence_pairs = Counter(
        tuple(sorted((u if u[0] == "X" else ("Y", 0), v if v[0] == "X" else ("Y", 0))))
        for u, v, _ in edges
    )
    assert max(sequence_pairs.values()) == 1
    assert min(w for _, _, w in edges) == n
    assert max(w for _, _, w in edges) == 4 * n

    frontiers = [
        enumerate_ends(n, edges, k, right) for k in range(n - 4) for right in (0, 1)
    ]
    assert sum(z for _, z in frontiers) == 2
    assert greedy_witness(n, edges) == 24 * n - 10
    for r in range(7, n + 1):
        joint_best(n, r, edges)
    size = min(n, 9)
    score, tested = direct_optimum(n, edges, size)
    if n >= 7:
        assert score == joint_best(n, size, edges)
    if size == 9:
        assert score == 56 * n - 20
        assert (
            score
            <= n * comb(9, 2) + sum(3 * n + i + 1 for i in range(n - 9, n))
            <= 72 * n
        )
    if 10 <= n <= 11:
        full, extra = direct_optimum(n, edges, n)
        assert full == joint_best(n, n, edges)
        tested += extra
    return {"frontier": sum(z for z, _ in frontiers), "dp": tested}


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


def main():
    if not __debug__:
        raise SystemExit("Use a Python interpreter with assertions enabled")
    instances = [check_instance(n) for n in range(5, 15)]
    summary = {
        "frontier_columns": sum(x["frontier"] for x in instances),
        "arbitrary_columns": sum(x["dp"] for x in instances),
        "rectangle": check_rectangle(),
    }
    print(json.dumps(summary, sort_keys=True))
    print("Direct edge checks and exhaustive continuation search passed.")


if __name__ == "__main__":
    main()
