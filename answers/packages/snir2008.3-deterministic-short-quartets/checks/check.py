from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import ceil, comb
import json
from pathlib import Path
import random
import sys

from short_quartets import Guide


def binary_trees(n):
    if n == 3:
        yield [(0, -1), (1, -1), (2, -1)]
    else:
        for tree in binary_trees(n - 1):
            for index, (a, b) in enumerate(tree):
                v = 2 - n
                yield tree[:index] + tree[index + 1:] + [(a, v), (v, b), (n - 1, v)]


def brute(edges):
    distances = {}
    graph = {}
    for u, v, length in edges:
        graph.setdefault(u, []).append((v, length))
        graph.setdefault(v, []).append((u, length))
    leaves = sorted(u for u, ns in graph.items() if len(ns) == 1)
    for leaf in leaves:
        stack = [(leaf, None, 0)]
        while stack:
            u, parent, distance = stack.pop()
            distances[leaf, u] = distance
            for v, length in graph[u]:
                if v != parent:
                    stack.append((v, u, distance + length))
    return {quartet: max(distances[a, b] for a, b in combinations(quartet, 2))
            for quartet in combinations(leaves, 4)}


def check():
    rng = random.Random(14592)
    guides = 0
    subsets = 0
    budget_checks = 0
    for n in range(4, 8):
        for tree in binary_trees(n):
            for unit in (True, False):
                edges = [(u, v, 1 if unit else Fraction(rng.randint(1, 11), rng.randint(1, 5)))
                         for u, v in tree]
                guide = Guide(edges)
                oracle = brute(edges)
                full = list(guide.ordered())
                assert len(full) == len(set(full)) == len(oracle)
                assert set(full) == oracle.keys()
                assert [oracle[q] for q in full] == sorted(oracle.values())
                assert list(Guide(list(reversed(edges))).ordered()) == full
                forced = guide.representatives()
                assert len(forced) == n - 3 and forced <= oracle.keys()
                for budget in (0, len(forced), min(2 * n, len(full)), len(full)):
                    assert guide.select(budget) == full[:budget]
                    unconstrained = sorted(oracle.values())[:budget]
                    assert sorted(oracle[q] for q in guide.select(budget)) == unconstrained
                    if budget >= n - 3:
                        selected = guide.select(budget, True)
                        assert len(selected) == len(set(selected)) == budget
                        assert forced <= set(selected)
                        minimum = sorted(d for q, d in oracle.items() if q not in forced)
                        assert sorted(oracle[q] for q in set(selected) - forced) == minimum[:budget-len(forced)]
                    budget_checks += 1
                assert guide.histogram() == Counter(oracle.values())
                for threshold in (0, oracle[full[len(full)//2]], oracle[full[-1]]):
                    assert list(guide.ordered(threshold)) == [q for q in full if oracle[q] <= threshold]
                assert guide.select(1, mandatory=(full[-1],)) == [full[-1]]
                if unit:
                    b = Fraction(6, 5)
                    assert guide.expected_size_budget(b) == ceil(sum(b ** -d for d in oracle.values()))
                guides += 1
                subsets += len(oracle)
    edges = [(u, v, 1) for u, v in next(binary_trees(5))]
    try:
        Guide(edges).select(1, True)
    except ValueError:
        pass
    else:
        raise AssertionError("undersized representative budget accepted")

    # A short-edge 4-cluster on one side can leave the fifth taxon inactive.
    edges = [(0, 5, 1), (1, 5, 1), (5, 7, 1), (7, 6, 1),
             (2, 6, 1), (3, 6, 1), (4, 7, 20)]
    guide = Guide(edges)
    assert guide.select(1) == [(0, 1, 2, 3)]
    assert any(4 in q for q in guide.select(2, True))
    print(f"{guides} guides, {subsets} quartet diameters, {budget_checks} budget checks")


def balanced_tree(leaves):
    root = -1
    branches = []
    queue = [(root, list(range(leaves)))]
    next_vertex = -2
    while queue:
        parent, labels = queue.pop()
        parts = (labels[:len(labels)//2], labels[len(labels)//2:])
        for part in parts:
            if len(part) == 1:
                branches.append((parent, part[0], 1))
            else:
                branches.append((parent, next_vertex, 1))
                queue.append((next_vertex, part))
                next_vertex -= 1
    # Suppress the degree-two root and retain unit lengths in the unrooted guide.
    first, second = [b for a, b, _ in branches if a == root]
    return [(a, b, w) for a, b, w in branches if a != root] + [(first, second, 1)]


def large():
    guide = Guide(balanced_tree(256))
    quartets = guide.select(1024, True)
    histogram = guide.histogram()
    assert len(quartets) == 1024 and len(set(quartets)) == 1024
    assert sum(histogram.values()) == comb(256, 4)
    print(f"256 leaves, 1,024 selected quartets, {sum(histogram.values()):,} counted without enumeration")


def cli(args):
    data = json.loads(Path(args[0]).read_text())
    guide = Guide([(u, v, Fraction(length)) for u, v, length in data["edges"]])
    print(json.dumps(guide.select(int(args[1]), "--representatives" in args[2:])))


if __name__ == "__main__":
    if len(sys.argv) > 1:
        cli(sys.argv[1:])
    else:
        check()
        large()
