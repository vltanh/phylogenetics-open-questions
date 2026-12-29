#!/usr/bin/env python3
"""Exact arithmetic recurrence and independent reticulation-insertion enumeration.

The enumeration never uses the root decomposition recurrence.  It starts with
ordinary labelled trees and inserts reticulation parents on incomparable edges.
The scalar binomial recurrence is proved in Scalar.lean. The separate labelled DP
implements the proved all-profile recurrence and is compared with insertion.
The Lean extremal classification and count hold for arbitrary finite label sets.
"""
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial
from pathlib import Path
import subprocess
from paired import adjacent, paired_count, paired_table, rising
from incidence import graph_classes
import argparse
import json
from labelled_dp import count_profile, count_networks

@lru_cache(maxsize=None)
def choose(n, k):
    return comb(n, k)


@lru_cache(maxsize=None)
def coefficient(o, s, d):
    """Fixed ordinary, single and double label sets.

    Exact recurrence proved in Lean, also checked against independent insertion.
    Python integers retain exact values. The root fork uses its least ordinary leaf.
    """
    if o <= 0 or s < 0 or d < 0:
        return 0
    answer = int(o == 1 and s == 0 and d == 0)
    if s:
        answer += s * coefficient(o, s - 1, d)
    for a in range(1, o):
        ca = choose(o - 1, a - 1)
        for b in range(s + 1):
            cb = ca * choose(s, b)
            for left_d in range(d + 1):
                for right_d in range(d - left_d + 1):
                    cross = d - left_d - right_d
                    ways = cb * choose(d, left_d) * choose(d - left_d, right_d)
                    answer += ways * coefficient(a, b + cross, left_d) * coefficient(
                        o - a, s - b + cross, right_d
                    )
    return answer


def network_count(n, k):
    if not 0 <= k <= n:
        return 0
    return comb(n, k) * coefficient(n - k, 0, k)


@lru_cache(maxsize=None)
def ordinary_trees(labels):
    if len(labels) == 1:
        return frozenset({("L", labels[0])})
    result = set()
    first, rest = labels[0], labels[1:]
    for left_size in range(len(rest)):
        for extra in combinations(rest, left_size):
            left = (first,) + extra
            right = tuple(x for x in rest if x not in extra)
            for lt in ordinary_trees(left):
                for rt in ordinary_trees(right):
                    result.add(("F", lt, rt))
    return frozenset(result)


def edge_addresses(tree, prefix=()):
    """Each vertex addresses its entering edge, including the stem edge ()."""
    yield prefix
    if tree[0] == "M":
        yield from edge_addresses(tree[2], prefix + (0,))
    elif tree[0] == "F":
        yield from edge_addresses(tree[1], prefix + (0,))
        yield from edge_addresses(tree[2], prefix + (1,))


def incomparable(p, q):
    return p[:len(q)] != q and q[:len(p)] != p


def insert_mark(tree, chosen, label, prefix=()):
    if tree[0] == "M":
        result = ("M", tree[1], insert_mark(tree[2], chosen, label, prefix + (0,)))
    elif tree[0] == "F":
        result = (
            "F", insert_mark(tree[1], chosen, label, prefix + (0,)),
            insert_mark(tree[2], chosen, label, prefix + (1,)),
        )
    else:
        result = tree
    return ("M", label, result) if prefix in chosen else result


def by_insertion(o, s, d):
    trees = ordinary_trees(tuple(range(o)))
    for r in range(s + d):
        next_trees = set()
        for tree in trees:
            edges = tuple(edge_addresses(tree))
            if r < s:
                choices = ((p,) for p in edges)
            else:
                choices = ((p, q) for p, q in combinations(edges, 2) if incomparable(p, q))
            for choice in choices:
                next_trees.add(insert_mark(tree, set(choice), r))
        trees = frozenset(next_trees)
    return trees


def label_counts(tree):
    if tree[0] == "L":
        return {tree[1]}, {}
    if tree[0] == "M":
        leaves, marks = label_counts(tree[2])
        assert tree[1] not in marks  # no shortcut through the same reticulation
        marks[tree[1]] = 1
        return leaves, marks
    l, lm = label_counts(tree[1])
    r, rm = label_counts(tree[2])
    assert not l & r and min(l) < min(r)
    return l | r, {x: lm.get(x, 0) + rm.get(x, 0) for x in lm.keys() | rm.keys()}


def chain(labels, ordinary):
    result = ("L", ordinary)
    for label in reversed(labels):
        result = ("M", label, result)
    return result


def check_folded_graph(tree, key=False):
    """Build an actual DAG and check the network properties independently."""
    labels, endpoints = label_counts(tree)
    ordinary, paired = len(labels), len(endpoints)
    outgoing, incoming = {}, {}
    kind = {}

    def node(v, role):
        outgoing.setdefault(v, set())
        incoming.setdefault(v, set())
        kind[v] = role
        return v

    def edge(u, v):
        assert v not in outgoing[u]
        outgoing[u].add(v)
        incoming[v].add(u)

    def build(t, path=()):
        if t[0] == "L":
            return node(("ordinary", t[1]), "leaf")
        v = node(("core", path), "tree")
        if t[0] == "M":
            edge(v, build(t[2], path + (0,)))
            r = node(("reticulation", ordinary + t[1]), "reticulation")
            leaf = node(("reticulate_leaf", ordinary + t[1]), "leaf")
            if not outgoing[r]:
                edge(r, leaf)
            edge(v, r)
        else:
            edge(v, build(t[1], path + (0,)))
            edge(v, build(t[2], path + (1,)))
        return v

    root = node(("stem",), "root")
    edge(root, build(tree))
    for v, role in kind.items():
        expected = {"root": (0, 1), "tree": (1, 2), "reticulation": (2, 1), "leaf": (1, 0)}[role]
        assert (len(incoming[v]), len(outgoing[v])) == expected
        if outgoing[v]:
            assert any(kind[w] != "reticulation" for w in outgoing[v])
        if role == "reticulation":
            assert all(kind[w] == "leaf" for w in outgoing[v])
    indegree = {v: len(parents) for v, parents in incoming.items()}
    ready, visited = [root], 0
    while ready:
        v = ready.pop()
        visited += 1
        for w in outgoing[v]:
            indegree[w] -= 1
            if indegree[w] == 0:
                ready.append(w)
    assert visited == len(kind), "directed cycle"
    for r in kind:
        if kind[r] != "reticulation":
            continue
        for parent in incoming[r]:
            seen, todo = set(), list(outgoing[parent] - {r})
            while todo:
                v = todo.pop()
                if v in seen:
                    continue
                seen.add(v)
                todo.extend(outgoing[v])
            assert r not in seen, "shortcut into a reticulation"


    assert visited == 2 * (ordinary + 2 * paired)
    taxa = sorted(v[1] for v in kind if kind[v] == "leaf")
    assert taxa == list(range(ordinary + paired))
    if not key:
        return None
    start, = outgoing[root]
    if kind[start] == "leaf":
        return ()
    other = tuple(v for v in kind if kind[v] == "tree" and v != start)

    def signature(order):
        rename = {v: i for i, v in enumerate((start,) + order)}
        arcs = tuple(sorted((rename[u], rename[v]) for u in rename for v in outgoing[u]
                            if v in rename))
        tips = tuple(rename[next(iter(incoming[("ordinary", i)]))] for i in range(ordinary))
        hybrids = tuple(tuple(sorted(rename[u] for u in incoming[("reticulation", i)]))
                        for i in range(ordinary, ordinary + paired))
        return arcs, tips, hybrids

    return min(signature(order) for order in permutations(other))


def check_crossovers():
    """Compare graph classes, generated cores and the paired table."""
    direct = []
    for o in range(1, 5):
        for d in range(3):
            if o + 2 * d - 1 > 5:
                continue
            graphs = graph_classes(o, d)
            folded = {check_folded_graph(t, key=True) for t in by_insertion(o, 0, d)}
            assert graphs == folded
            assert len(graphs) == coefficient(o, 0, d)
            direct.append({"ordinary": o, "paired": d, "classes": len(graphs)})
    grid = paired_table(9, 8)
    for o, row in enumerate(grid):
        for d, value in enumerate(row):
            assert coefficient(o, 0, d) == value
            for s in range(6):
                expected = value * rising(2 * o + 2 * d - 1, s) if o else 0
                assert coefficient(o, s, d) == expected
                if o == 2:
                    assert expected == factorial(s) * factorial(d) ** 2 * comb(2 * d + s + 2, s)
    for k in range(12):
        assert network_count(k + 3, k) == adjacent(k)
    return direct


def check_lean():
    """Read the compiled Lean program's output and compare independent evaluations."""
    lean = Path(__file__).resolve().parents[1] / "lean"
    output = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "scripts/RunScalar.lean"],
        cwd=lean, text=True)
    rows = [tuple(map(int, line.split())) for line in output.splitlines()]
    expected = [(n, k) for n in range(11) for k in range(n + 2)] + [(20, 5), (20, 10), (30, 15)]
    assert [(n, k) for n, k, _ in rows] == expected
    for n, k, count in rows:
        assert count == paired_count(n, k) == network_count(n, k)
        assert (count > 0) == ((n == 1 and k == 0) or k + 2 <= n)


def verify(max_work=8):
    records = []
    # o+s+2d bounds the actual insertion work for this independent enumeration.
    for o in range(1, 5):
        for s in range(3):
            for d in range(3):
                if o + s + 2 * d > max_work:
                    continue
                trees = by_insertion(o, s, d)
                assert len(trees) == coefficient(o, s, d), (o, s, d, len(trees), coefficient(o,s,d))
                marks = tuple(sorted(tuple(range(s)) + tuple(range(s, s+d)) * 2))
                assert count_profile(tuple(range(o)), marks) == len(trees)
                moved_ordinary = tuple(sorted([17, 4, 92, 1][:o]))
                moved_marks = tuple(sorted(3 * x + 7 for x in marks))
                assert count_profile(moved_ordinary, moved_marks) == len(trees)
                for tree in trees:
                    leaves, marks = label_counts(tree)
                    assert leaves == set(range(o))
                    assert marks == {r: (1 if r < s else 2) for r in range(s+d)}
                records.append({"ordinary": o, "single": s, "double": d, "count": len(trees)})
    # Boundary formula and known n=3,4 one-reticulation totals.
    for k in range(7):
        assert coefficient(1, k, 0) == factorial(k)
        assert coefficient(1, k, 1) == 0
    extremal_graphs = 0
    for k in range(5):
        inserted = by_insertion(2, 0, k)
        encoded = {("F", chain(p, 0), chain(q, 1))
                   for p in permutations(range(k)) for q in permutations(range(k))}
        assert inserted == encoded
        assert len(inserted) == factorial(k) ** 2
        for tree in inserted:
            check_folded_graph(tree)
        extremal_graphs += len(inserted)
    for k in range(7):
        assert coefficient(2, 0, k) == factorial(k) ** 2
    assert network_count(3, 1) == 3
    assert network_count(4, 1) + comb(4, 2) == 54
    total_profiles = 0
    for n in range(7):
        for k in range(n + 2):
            assert count_networks(n, k) == network_count(n, k) == paired_count(n, k)
            total_profiles += 1
    table = [{"n": n, "counts_by_k": [network_count(n,k) for k in range(n)]} for n in range(2,9)]
    return {"incidence": check_crossovers(), "verified_profiles": len(records), "extremal_graphs_checked": extremal_graphs, "labelled_dp_profiles_checked": len(records), "labelled_dp_all_taxon_profiles_checked": total_profiles, "method": "independent insertion on incomparable core edges", "profiles": records, "one_component_counts": table}

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--count", nargs=2, type=int, metavar=("N", "K"))
    parser.add_argument("--lean", action="store_true", help="compare the built Lean program")
    parser.add_argument("--snapshot", action="store_true", help="validate recorded data")
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--max-work", type=int, default=8)
    args = parser.parse_args()
    if args.count:
        print(paired_count(*args.count))
    else:
        result = verify(args.max_work)
        if args.lean:
            check_lean()
        if args.snapshot:
            here = Path(__file__).resolve().parent
            assert result == json.loads((here / "results.json").read_text())
            b = json.loads((here / "benchmark.json").read_text())
            assert paired_count(b["n"], b["k"]) == b["count"]
        if args.json:
            print(json.dumps(result, indent=2))
        else:
            print("PASS independent insertion, incidence, profile, table and boundary checks.")
            for row in result["one_component_counts"]:
                print(row["n"], row["counts_by_k"])
