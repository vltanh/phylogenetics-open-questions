#!/usr/bin/env python3
"""Test quartet reductions against unrooted trees and exercise the Lean algorithms."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb
from pathlib import Path
from random import Random
import json
import subprocess

from solve import expand, reduce_records, solve
from tree_profiles import all_quartets, displays, ordinary_edges, profile, trees


def check_tree(result, records):
    n = result["n"]
    t = result["tree"]
    arcs = t["children"]
    assert len(arcs) == n-1
    root = t["root"]
    adj = defaultdict(set)
    for parent, pair in enumerate(arcs, n):
        assert len(pair) == len(set(pair)) == 2
        for child in pair:
            adj[parent].add(child)
            adj[child].add(parent)
    assert root >= n and len(adj[root]) == 2 and set(adj) == set(range(2*n-1))
    seen, todo = set(), [root]
    while todo:
        v = todo.pop()
        if v in seen:
            continue
        seen.add(v)
        assert len(adj[v]) == (1 if v < n else 2 if v == root else 3)
        todo.extend(adj[v] - seen)
    assert seen == set(adj)
    assert all(displays(adj, q) for q in records)


def check_result(n, records, expected, ambient=False):
    result = solve(n, records, ambient)
    assert result["consistent"] == expected, (n, records, expected)
    if expected:
        check_tree(result, records)
    if result["active"]:
        delta, extra, both = result["slack"], result["excess"], result["overlap"]
        assert delta == extra + 4*both + 3*abs(result["x"]-result["y"])
        assert len(result["core_labels"]) <= extra+2
        assert 3*result["core_records"] <= 2*extra+both <= 2*delta
        assert delta > 2 or expected
    return result


def resolution(q):
    return tuple(sorted((tuple(sorted(q[:2])), tuple(sorted(q[2:])))))


def check_expansion(n, qs, expected, p):
    initial = check_result(n, qs, expected)
    single = all((0 in q) != (1 in q) for q in qs)
    for mode in ["balanced", "dense", "anchor", "ambient"]:
        n1, out = expand(n, qs, mode, p)
        assert len(set(map(resolution, out))) == len(out)
        if single:
            assert all((0 in q) != (1 in q) for q in out)
        r = check_result(n1, out, expected, mode == "ambient")
        if mode == "balanced":
            assert n1 == n+6*p and r["m"] == len(qs)+2*p
            assert r["x"] == initial["x"]+p and r["y"] == initial["y"]+p
            assert r["slack"] == initial["slack"]
            continue
        assert r["y"] == initial["y"]
        if mode == "dense":
            assert n1 == n+p and r["m"] == len(qs)+comb(n1-2, 3)-comb(n-2, 3)
            if p:
                assert ordinary_edges(out) == set(combinations(range(2, n1), 2))
            freq = Counter(v for q in out for v in q)
            assert all(freq[v] >= comb(p, 2) for v in range(2, n1))
            assert p < n or all(16*freq[v] >= n1*n1 for v in range(2, n1))
        else:
            assert n1 == n+2*p
            if mode == "anchor":
                assert r["x"] == initial["x"]+p and r["m"] == len(qs)+p
            else:
                assert out == qs and r["x"] == initial["x"]


def all_profiles(n, qs):
    return {profile(g, qs) for g in trees(n)}


def dense_profiles(n, p):
    qs = all_quartets(n)
    active = [q for q in qs if min(q) < 2]
    _, records = expand(n, active, "dense", p)
    more = records[len(active):]
    before = all_profiles(n, qs)
    after = {profile(g, qs) for g in trees(n+p) if all(displays(g, q) for q in more)}
    assert before == after


def test_sets(rng):
    queries = []
    for n in range(4, 8):
        qs = [q for q in all_quartets(n) if min(q) < 2]
        profiles = all_profiles(n, qs)
        if n <= 5:
            subsets = range(1 << len(qs))
        else:
            subsets = [sum(1 << i for i in rng.sample(range(len(qs)), rng.randint(2, 12)))
                       for _ in range(256)]
            subsets.extend(sorted(profiles)[:64])
        for s in subsets:
            records = [q for i, q in enumerate(qs) if s >> i & 1]
            expected = any(s & mask == s for mask in profiles)
            r = check_result(n, records, expected, ambient=True)
            if r["active"] and (n == 4 or rng.randrange(128 if n == 5 else 12) == 0):
                records = [q[2:] + q[1::-1] if rng.randrange(2) else q for q in records]
                p = rng.randrange(3)
                check_expansion(n, records, expected, p)
                if n <= 6:
                    queries.append((n, records, expected, p))
    for n, p in [(4, 1), (4, 2), (4, 3), (5, 2), (6, 1)]:
        dense_profiles(n, p)
    for n, qs in [(4, [(0, 1, 2, 3)]), (4, [(0, 1, 2, 3), (0, 2, 1, 3)]),
                  (5, [(0, 2, 3, 4), (1, 3, 2, 4)])]:
        check_expansion(n, qs, len(qs) == 1 or n == 5, n)
    bad = [(0, 2, 3, 4), (0, 3, 2, 4), (1, 5, 6, 7), (1, 8, 9, 10)]
    good = [bad[0], (0, 5, 6, 7), (1, 8, 9, 10), (1, 11, 12, 13)]
    for p in [0, 1, 7, 100]:
        for n, qs, expected in [(11, bad, False), (14, good, True)]:
            n1, out = expand(n, qs, "balanced", p)
            assert check_result(n1, out, expected)["slack"] == (0 if expected else 3)
    for n, qs in [(5, [(1, 1, 2, 3)]), (4, [(0, 1, 2, 3), (2, 3, 1, 0)]),
                  (6, [(2, 3, 4, 5)]), (4, [(0, 1, 2, 4)]), (5, [(0, 1, 2, 3)]),
                  (4, [(0, True, 2, 3)]), (4, [(1, 2, 3)])]:
        try:
            solve(n, qs)
        except ValueError:
            continue
        raise AssertionError((n, qs))
    return queries


def source_gadgets():
    # x, y, a, b, c, theta and phi have indices 0 through 6.
    original = [(0, 5, 3, 1), (0, 3, 6, 1), (0, 2, 4, 5), (1, 4, 2, 6)]
    orientations = set()
    for g in trees(7):
        if all(displays(g, t) for t in original):
            left = displays(g, (0, 2, 3, 1)) and displays(g, (0, 3, 4, 1))
            right = displays(g, (0, 4, 3, 1)) and displays(g, (0, 3, 2, 1))
            assert left != right
            orientations.add(left)
    assert orientations == {True, False}
    # Substitute a fresh label for a quartet with both references.
    masks = {profile(g, all_quartets(4)) for g in trees(5)
             if displays(g, (0, 2, 3, 4)) and displays(g, (3, 2, 4, 1))}
    assert masks == {profile(g, all_quartets(4)) for g in trees(4) if displays(g, (0, 2, 3, 1))}


def signs(n, clauses):
    triples = []
    first = 1+2*(n+1+len(clauses))
    for i, (a, b, c) in enumerate(clauses):
        aux = n+1+i
        for k, row in enumerate([(a, b, (aux, True)), ((aux, False), c, (n, True))]):
            base = first+6*i+3*k
            triples.append([base, base+1, base+2])
            for j, (v, positive) in enumerate(row):
                triples.append([2*v+2, 0, 2*v+1])
                triples.append([2*v+1+(positive != (j == 1)), base+j, 0])
    return triples


def assignment_check():
    for a, b, c in product([False, True], repeat=3):
        choices = []
        for aux in [False, True]:
            possible = True
            for x, y, z in [(a, b, aux), (not aux, c, False)]:
                orders = set()
                for u, v, w in product(range(1, 4), repeat=3):
                    left = u if x else -u
                    mid = -v if y else v
                    right = w if z else -w
                    if left < mid < right or right < mid < left:
                        orders.add((u, v, w))
                assert bool(orders) == (len({x, y, z}) > 1)
                if orders:
                    assert (1 if x == z else 3, 2, 3) in orders
                possible &= bool(orders)
            choices.append(possible)
        assert any(choices) == (a or b or c)
        assert choices[not (a or b)] == (a or b or c)


def verify_lean(queries, rng):
    inp = [{"n": n, "records": qs, "p": p,
            "clauses": [[[rng.randrange(n), bool(rng.randrange(2))] for _ in range(3)]
                        for _ in range(rng.randrange(5))]} for n, qs, _, p in queries]
    run = subprocess.run(["lake", "env", "lean", "--run", "scripts/RunQuartets.lean"],
                         cwd=Path(__file__).resolve().parents[1] / "lean",
                         input=json.dumps(inp), stdout=subprocess.PIPE, text=True, check=True)
    for (n, qs, expected, p), row, data in zip(queries, json.loads(run.stdout), inp, strict=True):
        recursive, tabulated, labels, core, info, balanced, dense, anchor, orders = row
        assert recursive == tabulated == expected
        assert (labels, [tuple(q) for q in core]) == reduce_records(n, qs)[:2]
        result = solve(n, qs)
        assert info == [result[name] for name in ["slack", "excess", "overlap"]]
        for mode, records in [("balanced", balanced), ("dense", dense), ("anchor", anchor)]:
            _, target = expand(n, qs, mode, p)
            assert sorted(map(resolution, records)) == sorted(map(resolution, target))
        assert orders == signs(n, data["clauses"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="compare the executable Lean functions")
    opts = parser.parse_args()
    rng = Random(2000)
    source_gadgets()
    assignment_check()
    queries = test_sets(rng)
    print("PASS source gadgets, ordering constraints, path profiles, bounds and tree witnesses")
    if opts.lean:
        verify_lean(queries, rng)
        print("PASS Lean and Python decision, reduction, expansion and ordering tests")


if __name__ == "__main__":
    main()
