#!/usr/bin/env python3
"""Exact checks of the concrete binary alignment, not of an assumed payoff table.

Exhaust all local refinements and all simple graphs through five graph vertices.
No third-party dependency. Fitch and Sankoff are implemented independently.
"""
from itertools import combinations, product
from collections import Counter


def port(kind):
    return {"N": (0, 1), "0": (0, 0), "1": (1, 1)}[kind]


def site_tree(resolutions, active, reverse=False):
    """Root on the L edge; all sites have L=0 and R=1."""
    tree = 1
    for i in range(len(resolutions) - 1, -1, -1):
        if i in active:
            a, b = (port("1"), port("0")) if reverse else (port("0"), port("1"))
        else:
            a, b = port("N"), port("N")
        r = resolutions[i]
        if r == "C":
            tree = ((a, b), tree)
        elif r == "A":
            tree = (a, (b, tree))
        elif r == "B":
            tree = (b, (a, tree))
        else:
            raise ValueError(r)
    return (0, tree)


def fitch(tree):
    if isinstance(tree, int):
        return 1 << tree, 0
    a, x = fitch(tree[0])
    b, y = fitch(tree[1])
    return (a & b, x + y) if a & b else (a | b, x + y + 1)


def sankoff(tree):
    if isinstance(tree, int):
        return (0, 10**6) if tree == 0 else (10**6, 0)
    a, b = sankoff(tree[0]), sankoff(tree[1])
    return tuple(min(a[s], a[1-s] + 1) + min(b[s], b[1-s] + 1) for s in (0, 1))


def align_score(resolutions, edges):
    n = len(resolutions)
    return sum(fitch(site_tree(resolutions, {i}, True))[1] for i in range(n)) + sum(
        fitch(site_tree(resolutions, {i, j}))[1] for i, j in edges)


def independent_number(n, edges):
    return max(s.bit_count() for s in range(1 << n)
               if all(not (s >> i & 1 and s >> j & 1) for i, j in edges))


def check():
    totals = Counter()
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        choices = list(product("CAB", repeat=n))
        raw = {}
        for r in choices:
            vs, es = [], []
            for i in range(n):
                tree = site_tree(r, {i}, True)
                cost = fitch(tree)[1]
                assert cost == min(sankoff(tree))
                assert cost == 2 * n - (r[i] == "B")
                vs.append(cost)
                totals["site_trees"] += 1
            for i, j in pairs:
                tree = site_tree(r, {i, j})
                cost = fitch(tree)[1]
                assert cost == min(sankoff(tree))
                assert cost == 2 * n - 2 + (r[i] != "A" and r[j] != "A")
                es.append(cost)
                totals["site_trees"] += 1
            raw[r] = sum(vs), es
        for mask in range(1 << len(pairs)):
            edges = [e for k, e in enumerate(pairs) if mask >> k & 1]
            used = [k for k in range(len(pairs)) if mask >> k & 1]
            K = 2 * n * n + (2 * n - 2) * len(edges)
            best = 10**9
            for r in choices:
                cost = raw[r][0] + sum(raw[r][1][k] for k in used)
                S = {i for i in range(n) if r[i] == "B"}
                Q = {i for i in range(n) if r[i] != "A"}
                assert cost == K - len(S) + sum(i in Q and j in Q for i, j in edges)
                canonical = tuple("A" if c == "C" else c for c in r)
                c_cost = raw[canonical][0] + sum(raw[canonical][1][k] for k in used)
                assert c_cost <= cost
                # Explicit independent-set extractor: delete the lower endpoint
                # of every edge induced by B; this is not an existential check.
                removed = {i for i, j in edges if i in S and j in S}
                I = S - removed
                assert all(not (i in I and j in I) for i, j in edges)
                assert len(I) >= K - cost
                best = min(best, cost)
                totals["graph_refinements"] += 1
            assert best == K - independent_number(n, edges)
            totals["graphs"] += 1
        print(f"n={n}: all {len(choices)} resolutions, all {1 << len(pairs)} graphs passed")
    print(dict(totals))


if __name__ == "__main__":
    check()
