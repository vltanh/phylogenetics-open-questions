"""Synthetic rooted graph, missing-triple and raw grouping verification."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
import json
from math import ceil
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from gall_coverage import first_fit, gall, induced, predecessors, schedule, signature, triple_probability
from chain import check_chains
from parity import check_parity
from applications import check_orders, check_actions, check_laws, check_hidden, check_menus


def choices(labels, minimum=1):
    for size in range(minimum, len(labels) + 1):
        yield from combinations(labels, size)


def deck(root, graph, masks):
    return tuple(signature(*induced(root, graph, chosen)) for chosen in masks)


def all_galls(labels):
    seen = set()
    for h in labels:
        ordinary = tuple(x for x in labels if x != h)
        for order in permutations(ordinary):
            for first_count in range(len(ordinary) + 1):
                arms = frozenset((order[:first_count], order[first_count:]))
                key = h, arms
                if key not in seen:
                    seen.add(key)
                    yield h, order[:first_count], order[first_count:]


def check_galls(stats):
    for n in range(3, 7):
        labels = tuple(range(n))
        for h, x, y in combinations(labels, 3):
            prefix = tuple(i for i in labels if i not in (h, x, y))
            other_arm = prefix[-1:]
            original = gall(h, prefix[:-1] + (x, y), other_arm)
            swapped = gall(h, prefix[:-1] + (y, x), other_arm)
            assert signature(*original) != signature(*swapped)
            for subset in choices(labels):
                if {h, x, y} <= set(subset):
                    continue
                assert signature(*induced(*original, subset)) == signature(*induced(*swapped, subset))
                stats["invisible_subset_comparisons"] += 1
            for subset in choices(labels, 3):
                if {h, x, y} <= set(subset):
                    assert signature(*induced(*original, subset)) != signature(*induced(*swapped, subset))
            stats["missing_triple_witnesses"] += 1
        trinet_sets = set()
        trinets = list(combinations(labels, 3))
        for h, left, right in all_galls(labels):
            graph = gall(h, left, right)
            key = deck(*graph, trinets)
            assert key not in trinet_sets
            trinet_sets.add(key)
            for a, b in combinations((t for t in labels if t != h), 2):
                occupied = {a, b}
                observed_left = tuple(t for t in left if t in occupied)
                observed_right = tuple(t for t in right if t in occupied)
                assert signature(*induced(*graph, (h, a, b))) == (
                    "gall", h, frozenset((observed_left, observed_right)))
                stats["anchored_pair_records"] += 1
            stats["gall_topologies_encoded"] += 1


def reachable(graph, source, dest):
    seen = {source}
    queue = [source]
    for v in queue:
        for u in graph[v] - seen:
            seen.add(u)
            queue.append(u)
    return dest in seen


def random_graph(n, reticulations, rng):
    graph = {("leaf", i): set() for i in range(n)}
    roots = list(graph)
    for i in range(n - 1):
        children = rng.sample(roots, 2)
        root = ("branch", i)
        graph[root] = set(children)
        roots = [v for v in roots if v not in children] + [root]
    for i in range(reticulations):
        arcs = [(u, v) for u, children in graph.items() for v in children]
        options = [(source, dest) for source in arcs for dest in arcs
                   if source != dest and not reachable(graph, dest[1], source[0])]
        a, b = rng.choice(options)
        parent, hybrid = ("insert", i), ("hybrid", i)
        graph[a[0]].remove(a[1])
        graph[b[0]].remove(b[1])
        graph[a[0]].add(parent)
        graph[b[0]].add(hybrid)
        graph[parent] = {a[1], hybrid}
        graph[hybrid] = {b[1]}
    return roots[0], graph


def check_restriction_composition(stats):
    rng = random.Random(758494)
    for n in range(3, 9):
        for retics in range(4):
            for _ in range(10):
                graph = random_graph(n, retics, rng)
                for _ in range(16):
                    larger = rng.sample(tuple(range(n)), rng.randrange(3, n + 1))
                    smaller = rng.sample(larger, rng.randrange(2, len(larger) + 1))
                    assert induced(*induced(*graph, larger), smaller) == induced(*graph, smaller)
                    stats["nested_restriction_comparisons"] += 1
                stats["rooted_binary_graphs"] += 1


def isomorphic(left, right):
    r1, g1 = left
    r2, g2 = right
    if len(g1) != len(g2):
        return False

    def properties(root, graph, v):
        return v == root, v if not graph[v] else None, len(graph[v]), len(predecessors(graph)[v])

    choices = {v: [u for u in g2 if properties(r1, g1, v) == properties(r2, g2, u)] for v in g1}
    vertices = sorted(g1, key=lambda v: len(choices[v]))
    assignment = {}

    def extend(i, used):
        if i == len(vertices):
            return True
        v = vertices[i]
        for u in choices[v]:
            if u in used or any((w in g1[v]) != (m in g2[u]) or
                                (v in g1[w]) != (u in g2[m])
                                for w, m in assignment.items()):
                continue
            assignment[v] = u
            if extend(i+1, used | {u}):
                return True
            del assignment[v]
        return False

    return extend(0, set())


def check_published_level_three(stats):
    # van Iersel et al. 2022, Figure 1. Insert a on the left or right root arc.
    base = {"L": {"B", "Q"}, "R": {"D", "P"}, "P": {"B", "C"}, "Q": {"C", "D"},
            "B": {("leaf", "b")}, "C": {("leaf", "c")}, "D": {("leaf", "d")},
            **{("leaf", x): set() for x in ("a", "b", "c", "d")}}
    left = {"root": {"A", "R"}, "A": {("leaf", "a"), "L"}, **base}
    right = {"root": {"L", "A"}, "A": {("leaf", "a"), "R"}, **base}
    labels = ("a", "b", "c", "d")
    assert not isomorphic(("root", left), ("root", right))
    for graph in (left, right):
        assert induced("root", graph, labels) == ("root", graph)
        core = {u for u in graph if graph[u]}
        edge_set = {(u, v) for u in core for v in graph[u] if v in core}
        assert len(edge_set) - len(core) + 1 == 3
        for removed in edge_set:
            neighbor = {u: set() for u in core}
            for u, v in edge_set - {removed}:
                neighbor[u].add(v)
                neighbor[v].add(u)
            assert all(reachable(neighbor, "root", u) for u in core)
    for subset in choices(labels):
        if len(subset) < 4:
            assert isomorphic(induced("root", left, subset), induced("root", right, subset))
            stats["level_three_proper_restrictions"] += 1


def check_grouping(stats):
    for n in range(3, 28, 2):
        labels = tuple(range(n))
        all_triples = set(combinations(labels, 3))
        for capacity in range(3, n + 1):
            observed = set()
            rounds = list(schedule(labels, capacity))
            m = ceil(n / (capacity // 3))
            assert len(rounds) <= 4 * m*m
            for permutation in rounds:
                assert sorted(permutation) == list(labels)
                groups = first_fit(((x, 1) for x in permutation), capacity)
                assert all(len(group) <= capacity for group in groups)
                assert sorted(x for group in groups for x in group) == list(labels)
                for group in groups:
                    observed.update(combinations(sorted(group), 3))
                stats["first_fit_rounds"] += 1
            assert observed == all_triples
            stats["schedules"] += 1
    for n in range(3, 8):
        for capacity in range(3, n + 1):
            total = correct = 0
            for permutation in permutations(range(n)):
                groups = first_fit(((x, 1) for x in permutation), capacity)
                correct += any({0, 1, 2} <= set(group) for group in groups)
                total += 1
            assert Fraction(correct, total) == triple_probability(n, capacity)
            stats["random_probabilities"] += 1
    rng = random.Random(13)
    for _ in range(28):
        capacity = rng.randrange(3, 9)
        sizes = {i: rng.randrange(1, capacity + 1) for i in range(6)}
        covered = set()
        for permutation in permutations(sizes):
            for group in first_fit(((i, sizes[i]) for i in permutation), capacity):
                covered.update(combinations(sorted(group), 3))
        assert covered == {ts for ts in combinations(sizes, 3)
                           if sum(sizes[t] for t in ts) <= capacity}
        stats["weighted_item_profiles"] += 1


def main():
    stats = Counter()
    check_galls(stats)
    check_restriction_composition(stats)
    check_published_level_three(stats)
    check_grouping(stats)
    check_orders(stats)
    check_actions(stats)
    check_hidden(stats, isomorphic)
    check_laws(stats, all_galls)
    check_menus(stats)
    check_parity(stats)
    check_chains(stats, isomorphic)
    print(json.dumps(dict(stats), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
