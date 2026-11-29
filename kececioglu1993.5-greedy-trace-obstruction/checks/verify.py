#!/usr/bin/env python3
"""Independent exact checks on literal alignment graphs, not on score formulas.

The optimum uses the complete three-row alignment dynamic program. The heuristic
builds exposed components and their source SCCs, computes cuts from input edges,
and chooses a least-cut column over all source SCCs. Both immediate-successor and
full-row-precedence conventions are checked. No third-party packages are needed.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, product
import json

Vertex = tuple[int, int]
State = tuple[int, int, int]


@dataclass(frozen=True)
class Instance:
    lengths: State
    edges: tuple[tuple[Vertex, Vertex, int], ...]

    def reversed(self) -> "Instance":
        def rev(v: Vertex) -> Vertex:
            return (v[0], self.lengths[v[0]] - 1 - v[1])
        return Instance(self.lengths, tuple((rev(u), rev(v), w) for u, v, w in self.edges))


def family(p: tuple[int, ...], a: int, b: int) -> Instance:
    n = len(p)
    edges = [((0, i), (1, i + 2), w) for i, w in enumerate(p)]
    edges += [((0, n + 1), (2, 0), a), ((1, 0), (2, 0), b)]
    return Instance((n + 2, n + 2, 1), tuple(edges))


def subsets(items):
    items = tuple(items)
    for k in range(1, len(items) + 1):
        for selected in combinations(items, k):
            yield frozenset(selected)


def frontier(I: Instance, s: State):
    return frozenset((r, s[r]) for r in range(3) if s[r] < I.lengths[r])


def advance(s: State, C: frozenset[Vertex]) -> State:
    rows = {v[0] for v in C}
    return tuple(s[r] + (r in rows) for r in range(3))


def gain(I: Instance, C):
    return sum(w for u, v, w in I.edges if u in C and v in C)


def loss(I: Instance, s: State, C):
    return sum(w for u, v, w in I.edges
               if u[1] >= s[u[0]] and v[1] >= s[v[0]] and ((u in C) != (v in C)))


def optimum(I: Instance):
    @lru_cache(None)
    def dp(s):
        F = frontier(I, s)
        if not F:
            return 0
        return max(gain(I, C) + dp(advance(s, C)) for C in subsets(F))
    return dp((0, 0, 0))


def components(vertices, edges):
    pending = set(vertices)
    output = []
    while pending:
        todo = [min(pending)]
        C = set()
        while todo:
            u = todo.pop()
            if u not in pending:
                continue
            pending.remove(u)
            C.add(u)
            for x, y, _ in edges:
                if x == u and y in pending:
                    todo.append(y)
                if y == u and x in pending:
                    todo.append(x)
        output.append(frozenset(C))
    return output


def component_graph(I: Instance, s: State, convention: str):
    comps = components(frontier(I, s), I.edges)
    extended = []
    for C in comps:
        E = set(C)
        for u, v, _ in I.edges:
            if u in C and v[1] >= s[v[0]]:
                E.add(v)
            if v in C and u[1] >= s[u[0]]:
                E.add(u)
        extended.append(E)
    arcs = set()
    for i, X in enumerate(extended):
        for j, Y in enumerate(extended):
            if any(u[0] == v[0] and
                   (u[1] + 1 == v[1] if convention == "immediate" else u[1] < v[1])
                   for u in X for v in Y):
                arcs.add((i, j))
    return comps, arcs


def source_components(k: int, arcs):
    reach = {(i, i) for i in range(k)} | set(arcs)
    for m in range(k):
        for i in range(k):
            for j in range(k):
                if (i, m) in reach and (m, j) in reach:
                    reach.add((i, j))
    return {i for i in range(k)
            if not any((j, i) in reach and (i, j) not in reach for j in range(k))}


def greedy_options(I: Instance, s: State, convention: str):
    comps, arcs = component_graph(I, s, convention)
    sources = source_components(len(comps), arcs)
    cols = set()
    for i in sources:
        for C in subsets(comps[i]):
            if len(components(C, I.edges)) == 1:
                cols.add(C)
    if not cols:
        return ()
    best = min(loss(I, s, C) for C in cols)
    return tuple(sorted((C for C in cols if loss(I, s, C) == best), key=lambda C: sorted(C)))


def greedy(I: Instance, convention: str):
    s = (0, 0, 0)
    score = 0
    trace = []
    while s != I.lengths:
        opts = greedy_options(I, s, convention)
        assert len(opts) == 1, ("unexpected tie", s, opts, I)
        C = opts[0]
        score += gain(I, C)
        trace.append(sorted(C))
        s = advance(s, C)
    return score, trace


def structural_checks(I: Instance):
    adj = {}
    by_pair = {}
    for u, v, _ in I.edges:
        assert u[0] < v[0]
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
        by_pair.setdefault((u[0], v[0]), []).append((u[1], v[1]))
    assert max(map(len, adj.values()), default=0) <= 2
    for u, v, _ in I.edges:
        assert len(adj[u]) == 1 or len(adj[v]) == 1
    for matches in by_pair.values():
        lefts, rights = zip(*sorted(matches))
        assert len(set(lefts)) == len(lefts)
        assert all(x < y for x, y in zip(rights, rights[1:]))
    assert all(not (v in adj.get(v, set())) for v in adj)


def run_checks():
    exact_cases = 0
    greedy_cases = 0
    for n in range(5):
        for p in product(range(3), repeat=n):
            for a, b in product(range(4), repeat=2):
                I = family(p, a, b)
                structural_checks(I)
                expected = max(a + b, sum(p) + max(a, b))
                assert optimum(I) == expected, (p, a, b)
                exact_cases += 1
                if a > 0 and b > 0 and all(w < min(a, b) for w in p):
                    for direction in (I, I.reversed()):
                        for convention in ("immediate", "full"):
                            observed, _ = greedy(direction, convention)
                            assert observed == a + b, (p, a, b, convention)
                            greedy_cases += 1
                    for i in range(n):
                        _, immediate = component_graph(I, (i, 0, 0), "immediate")
                        _, full = component_graph(I, (i, 0, 0), "full")
                        assert immediate == set()
                        assert (0, 1) in full and (1, 0) in full
    examples = []
    for n in (5, 10, 25, 100):
        I = family((1,) * n, 2, 2)
        values = [greedy(J, c)[0] for J in (I, I.reversed()) for c in ("immediate", "full")]
        assert values == [4] * 4
        examples.append({"n": n, "greedy": 4, "optimum": n + 2})
    return {"exact_dp_cases": exact_cases, "greedy_direction_convention_cases": greedy_cases,
            "large_examples": examples, "lean_compilation": "not run"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--example", type=int)
    args = parser.parse_args()
    if args.example is not None:
        n = args.example
        if n < 0:
            parser.error("example size must be nonnegative")
        I = family((1,) * n, 2, 2)
        observed, trace = greedy(I, "immediate")
        print(json.dumps({"lengths": I.lengths, "edges": I.edges, "trace": trace,
                          "greedy": observed, "optimum": max(4, n + 2)}, indent=2))
    else:
        print(json.dumps(run_checks(), indent=2))
