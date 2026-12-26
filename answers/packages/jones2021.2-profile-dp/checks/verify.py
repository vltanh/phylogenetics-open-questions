#!/usr/bin/env python3
"""Independent exhaustive tests. This is not a Lean kernel check."""
from itertools import product
import json
import random
from pathlib import Path

from profile_dp import (adjacency, bounded_distance, directed_distance, exact_distance,
                        fitch, display, elimination_bags, validate_agreement_forest,
                        Engine)


def all_trees(n):
    trees = [((0, -1), (1, -1), (2, -1))]
    for leaf in range(3, n):
        next_trees = []
        for edges in trees:
            internal = 1 - leaf
            for i, (u, v) in enumerate(edges):
                next_trees.append(edges[:i] + edges[i + 1:] +
                                  ((u, internal), (v, internal), (leaf, internal)))
        trees = next_trees
    return trees


def characters(n, q):
    """Restricted-growth strings: one representative per state relabelling."""
    def rec(prefix, largest):
        if len(prefix) == n:
            yield tuple(prefix)
            return
        for c in range(min(q - 1, largest + 1) + 1):
            yield from rec(prefix + [c], max(c, largest))
    yield from rec([0], 0)


def sankoff(edges, character, q):
    """Independent integer-cost DP, not the profile engine or Fitch sets."""
    graph = adjacency(edges)
    root = next(iter(graph))
    parent, order = {root: None}, [root]
    for v in order:
        for w in graph[v]:
            if w != parent[v]:
                parent[w] = v
                order.append(w)
    score = {}
    for v in reversed(order):
        score[v] = [0 if v not in character or character[v] == c else 10**6 for c in range(q)]
        for w in graph[v]:
            if parent.get(w) != v:
                continue
            for c in range(q):
                score[v][c] += min(score[w][d] + (c != d) for d in range(q))
    return min(score[root])


def brute_distances(edges1, edges2, n, q):
    forward = reverse = 0
    for colors in characters(n, q):
        char = dict(enumerate(colors))
        s1, s2 = sankoff(edges1, char, q), sankoff(edges2, char, q)
        assert fitch(edges1, char) == s1 and fitch(edges2, char) == s2
        forward, reverse = max(forward, s1 - s2), max(reverse, s2 - s1)
    return forward, reverse


def expect_invalid(action):
    try:
        action()
    except ValueError:
        return
    raise AssertionError("invalid certificate accepted")


def run():
    rng = random.Random(20261129)
    count = 0
    widthmax = spanmax = recordsmax = 0
    for n in range(3, 6):
        trees = all_trees(n)
        for i, t1 in enumerate(trees):
            for t2 in trees[i:]:
                q = 2
                expected = brute_distances(t1, t2, n, q)
                for orient, (a, b) in enumerate(((t1, t2), (t2, t1))):
                    answer = directed_distance(a, b, list(range(n)), q)
                    assert answer["value"] == expected[orient]
                    widthmax = max(widthmax, answer["width"])
                    spanmax = max(spanmax, answer["stats"]["max_profile_span"])
                    recordsmax = max(recordsmax, answer["stats"]["max_records"])
                    count += 1
    # Higher alphabets and independently chosen elimination orders exercise all
    # transitions, multiple joins, and the full response table, rather than a
    # scalar min/max approximation.
    for n, q, trials in [(5, 3, 15), (6, 2, 20), (6, 3, 10)]:
        trees = all_trees(n)
        for trial in range(trials):
            t1, t2 = rng.choice(trees), rng.choice(trees)
            expected = brute_distances(t1, t2, n, q)
            answer = bounded_distance(t1, t2, list(range(n)), q)
            assert answer["value"] == max(expected)
            count += 2
            if n == 5 and q == 3 and trial < 3:
                graph, _, _, _ = display(t1, t2, range(n))
                order = list(graph)
                rng.shuffle(order)
                answer = directed_distance(t1, t2, list(range(n)), q, order)
                assert answer["value"] == expected[0]
                count += 1
    t1, t2 = all_trees(4)[:2]
    # Validate the unrestricted fallback on small instances and checked AF
    # bounds on non-identical trees; one singleton plus a triple is an AF.
    full = exact_distance(t1, t2, list(range(4)))
    assert full["value"] == 1
    assert exact_distance(t1, t2, list(range(4)), [[0], [1, 2, 3]])["value"] == 1
    assert exact_distance(t1, t1, list(range(4)), [[0, 1, 2, 3]])["value"] == 0
    assert bounded_distance(t1, t2, list(range(4)), 1)["value"] == 0
    assert validate_agreement_forest(t1, t2, list(range(4)), [[0], [1], [2], [3]]) == 3
    expect_invalid(lambda: validate_agreement_forest(t1, t2, list(range(4)), [[0, 1, 2, 3]]))
    expect_invalid(lambda: validate_agreement_forest(t1, t2, list(range(4)), [[0, 1], [1, 2, 3]]))
    expect_invalid(lambda: validate_agreement_forest(t1, t2, list(range(4)), [[0, 2], [1, 3]]))
    graph, _, _, _ = display(t1, t2, range(4))
    expect_invalid(lambda: elimination_bags(graph, list(graph)[:-1]))
    expect_invalid(lambda: elimination_bags(graph, [next(iter(graph))] * len(graph)))
    expect_invalid(lambda: Engine(0, set()))
    expect_invalid(lambda: exact_distance(t1, t2, [0, 1, 2, 3, 3]))
    # Distinct hashable vertex labels can have equal string representations.
    # The internal edge 1--"1" must still contribute its restricted split.
    relabel = {0: "a", 1: "b", 2: "c", 3: "d", -1: 1, -2: "1"}
    mixed1 = [(relabel[u], relabel[v]) for u, v in t1]
    mixed2 = [(relabel[u], relabel[v]) for u, v in t2]
    expect_invalid(lambda: validate_agreement_forest(
        mixed1, mixed2, ["a", "b", "c", "d"], [["a", "b", "c", "d"]]))
    # A scalar summary of each branch is unsound: a=(0,1), b=(1,0)
    # have individual minima 0 but their pointwise sum has minimum 1.
    a, b = (0, 1), (1, 0)
    assert min(x + y for x, y in zip(a, b)) == 1 > min(a) + min(b)
    result = {"status": "passed", "directed_profile_oracle_comparisons": count,
              "exact_fallback_cases": 1, "checked_af_cases": 4,
              "invalid_input_cases": 8, "observed_max_width_n_le_5": widthmax,
              "observed_max_span_n_le_5": spanmax,
              "observed_max_records_n_le_5": recordsmax}
    print(json.dumps(result, indent=2, sort_keys=True))
    return result


if __name__ == "__main__":
    result = run()
    (Path(__file__).parent / "results.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
