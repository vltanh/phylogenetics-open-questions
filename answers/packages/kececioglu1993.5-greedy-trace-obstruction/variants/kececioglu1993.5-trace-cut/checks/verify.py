"""Check the cut obstructions using literal weighted graphs and alignment DP."""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, pairwise, product

Vertex = tuple[int, int]
Column = frozenset[Vertex]


@dataclass(frozen=True)
class Instance:
    lengths: tuple[int, ...]
    edges: tuple[tuple[Vertex, Vertex, int], ...]

    def vertices(self):
        return frozenset((i, j) for i, n in enumerate(self.lengths) for j in range(n))


def family(p: tuple[int, ...], a: int, b: int) -> Instance:
    n = len(p)
    edges = [((0, i), (1, i + 2), w) for i, w in enumerate(p)]
    edges += [((0, n + 1), (2, 0), a), ((1, 0), (2, 0), b)]
    return Instance((n + 2, n + 2, 1), tuple(edges))


def grid(n: int, p: int, w: int) -> Instance:
    edges = [((i, 0), (n + j, 2), p) for i, j in product(range(n), repeat=2)]
    for i in range(n):
        for k in range(2):
            edges.extend([((i, k + 1), (2 * n, k), w), ((n + i, k), (2 * n, k), w)])
    return Instance((3,) * (2 * n) + (2,), tuple(edges))


def structural_checks(ins: Instance, forest=False):
    by_pair = {}
    graph = {}
    vertices = ins.vertices()
    for u, v, w in ins.edges:
        assert u in vertices and v in vertices and u[0] < v[0] and w >= 0
        graph.setdefault(u, set()).add(v)
        graph.setdefault(v, set()).add(u)
        by_pair.setdefault((u[0], v[0]), []).append((u[1], v[1]))
    if forest:
        assert all(len(neighbors) <= 2 for neighbors in graph.values())
        assert all(len(graph[u]) == 1 or len(graph[v]) == 1 for u, v, _ in ins.edges)
    for matches in by_pair.values():
        lefts, rights = zip(*sorted(matches))
        assert len(set(lefts)) == len(lefts)
        assert all(x < y for x, y in pairwise(rights))


def subsets(items, zero=False):
    items = tuple(sorted(items))
    for k in range(int(not zero), len(items) + 1):
        for choice in combinations(items, k):
            yield frozenset(choice)


def frontier(live: Column, reverse: bool):
    order = max if reverse else min
    rows = {}
    for i, j in live:
        rows[i] = order(j, rows.get(i, j))
    return frozenset(rows.items())


def gain(ins: Instance, C: Column):
    return sum(w for u, v, w in ins.edges if u in C and v in C)


def loss(ins: Instance, live: Column, C: Column):
    return sum(
        w for u, v, w in ins.edges if u in live and v in live and ((u in C) != (v in C))
    )


def optimum(ins: Instance):
    @lru_cache(None)
    def score(live):
        if not live:
            return 0
        return max(
            gain(ins, C) + score(live - C) for C in subsets(frontier(live, False))
        )

    return score(ins.vertices())


def components(ins: Instance, S: Column):
    unseen = set(S)
    while unseen:
        todo = [unseen.pop()]
        found = set()
        while todo:
            u = todo.pop()
            found.add(u)
            for v, w, _ in ins.edges:
                z = w if v == u else v if w == u else None
                if z in unseen:
                    todo.append(z)
                    unseen.remove(z)
        yield frozenset(found)


def graph(ins, live, reverse, immediate, extend_tail):
    parts = list(components(ins, frontier(live, reverse)))
    extended = []
    for S in parts:
        block = set(S)
        for u, v, _ in ins.edges:
            if u in S and v in live:
                block.add(v)
            if v in S and u in live:
                block.add(u)
        extended.append(block)

    def before(u, v):
        diff = (v[1] - u[1]) * (-1 if reverse else 1)
        return u[0] == v[0] and (diff == 1 if immediate else diff > 0)

    tails = extended if extend_tail else parts
    arcs = {
        (i, j)
        for i, X in enumerate(tails)
        for j, Y in enumerate(extended)
        if any(before(u, v) for u in X for v in Y)
    }
    return parts, arcs


def sources(parts, arcs):
    reach = [{i} for i in range(len(parts))]
    for i, j in arcs:
        reach[i].add(j)
    for m in range(len(parts)):
        for r in reach:
            if m in r:
                r.update(reach[m])
    unseen = set(range(len(parts)))
    while unseen:
        i = min(unseen)
        scc = {j for j in reach[i] if i in reach[j]}
        unseen -= scc
        if not any(i in r and j not in scc for j, r in enumerate(reach)):
            yield tuple(parts[j] for j in sorted(scc))


def choices(ins, live, reverse, immediate, extend_tail, policy):
    parts, arcs = graph(ins, live, reverse, immediate, extend_tail)
    candidates = []
    for scc in sources(parts, arcs):
        local = [
            (loss(ins, live, C), C)
            for S in scc
            for C in subsets(S)
            if len(list(components(ins, C))) == 1
        ]
        if policy == "any":
            candidates.extend(local)
        else:
            least = min(w for w, _ in local)
            candidates.extend((w, C) for w, C in local if w == least)
    if policy == "least":
        least = min(w for w, _ in candidates)
        return [C for w, C in candidates if w == least]
    return [C for _, C in candidates]


def walk(ins, reverse=False, immediate=True, extend_tail=True):
    live = ins.vertices()
    total = 0
    trace = []
    while live:
        opts = choices(ins, live, reverse, immediate, extend_tail, "least")
        assert len(opts) == 1, opts
        C = opts[0]
        total += gain(ins, C)
        live -= C
        trace.append(sorted(C))
    return total, trace


def outcomes(ins, immediate, policy, lookahead=1):
    @lru_cache(None)
    def options(live):
        mode = policy if lookahead == 1 else "any"
        return set().union(
            *(
                choices(ins, live, rev, immediate, t, mode)
                for rev, t in product([False, True], repeat=2)
            )
        )

    @lru_cache(None)
    def future(live, d):
        if not live or not d:
            return 0
        return min(loss(ins, live, C) + future(live - C, d - 1) for C in options(live))

    @lru_cache(None)
    def scores(live):
        if not live:
            return {0}
        allowed = options(live)
        if lookahead > 1:
            target = future(live, lookahead)
            allowed = [
                C
                for C in allowed
                if loss(ins, live, C) + future(live - C, lookahead - 1) == target
            ]
        return {gain(ins, C) + r for C in allowed for r in scores(live - C)}

    return scores(ins.vertices())


def grid_sources(n):
    ins = grid(n, 1, 1)
    left = frozenset((i, 0) for i in range(n))
    right = frozenset((n + j, 2) for j in range(n))
    for a, b in product(subsets(left), subsets(right)):
        live = ins.vertices() - (left - a) - (right - b)
        for rev, t in product([False, True], repeat=2):
            parts, arcs = graph(ins, live, rev, True, t)
            found = list(sources(parts, arcs))
            assert all(len(g) == len(g[0]) == 1 for g in found)
            assert set().union(*(g[0] for g in found)) == (b if rev else a)


def run_checks():
    for n in range(5):
        for p in product(range(3), repeat=n):
            for a, b in product(range(4), repeat=2):
                ins = family(p, a, b)
                structural_checks(ins, True)
                assert optimum(ins) == max(a + b, sum(p) + max(a, b))
                if all(w < min(a, b) for w in p) and min(a, b) > 0:
                    for rev, immediate, ext in product([False, True], repeat=3):
                        assert walk(ins, rev, immediate, ext)[0] == a + b
                    for i in range(n):
                        live = ins.vertices() - {(0, j) for j in range(i)}
                        for ext in (False, True):
                            assert graph(ins, live, False, True, ext)[1] == set()
                            assert {(0, 1), (1, 0)} <= graph(
                                ins, live, False, False, ext
                            )[1]
    for n in (5, 10, 25, 100):
        ins = family((1,) * n, 2, 2)
        assert all(
            walk(ins, rev, imm)[0] == 4 for rev, imm in product([False, True], repeat=2)
        )
    for n in (3, 5, 9):
        ins = family((1,) * n, 2, 2)
        assert max(outcomes(ins, True, "least")) == 4
        assert max(outcomes(ins, False, "source")) == 4
        assert max(outcomes(ins, True, "source")) == n + 2
        for H in (2, 3):
            g = family((1,) * n, H + 1, H + 1)
            assert max(outcomes(g, False, "any", H)) <= 2 * (H + 1)
    for n in range(1, 6):
        grid_sources(n)
    for n in (1, 2, 3):
        for p, w in ((1, 1), (7, 1), (1, 3)):
            ins = grid(n, p, w)
            structural_checks(ins, n == 1)
            assert optimum(ins) == max(4 * n * w, n * (n * p + 2 * w))
            assert max(outcomes(ins, True, "source")) == 4 * n * w
            if n <= 2:
                assert max(outcomes(ins, True, "any")) == 4 * n * w
    print("PASS order, degree, exact alignment, exposed components and cut tables")
    print("PASS every tested source, scan direction, lookahead and source restriction")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--example", type=int)
    args = parser.parse_args()
    if args.example is None:
        run_checks()
    else:
        n = args.example
        if n < 0:
            parser.error("example size must be nonnegative")
        ins = family((1,) * n, 2, 2)
        observed, trace = walk(ins)
        print(
            json.dumps(
                {
                    "lengths": ins.lengths,
                    "edges": ins.edges,
                    "trace": trace,
                    "greedy": observed,
                    "optimum": max(4, n + 2),
                },
                indent=2,
            )
        )
