#!/usr/bin/env python3
"""Audit the trace decomposition, normalization and numerical examples."""

from fractions import Fraction
from itertools import product
import json
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from trace_indices import conditional_indices, cost_table, maximum_cost, minimum_cost, parsimony
from trace_indices import trace_components, traverse_tree


LEAVES = ("A", "B", "C", "D")
EDGES = (("A", "u"), ("B", "u"), ("C", "v"), ("D", "v"), ("u", "v"))
HISTORY_ONE = dict(zip((*LEAVES, "u", "v"), ("A-", "C-", "AA", "AC", "A-", "AA")))
HISTORY_TWO = dict(zip((*LEAVES, "u", "v"), ("-A", "-C", "AA", "AC", "-A", "AA")))


def project(rows, edges=EDGES):
    words = {v: row.replace("-", "") for v, row in rows.items()}
    pairs = []
    for a, b in edges:
        columns = [(x, y) for x, y in zip(rows[a], rows[b]) if (x, y) != ("-", "-")]
        left = "".join(x for x, _ in columns)
        right = "".join(y for _, y in columns)
        pairs.append((a, b, left, right))
    return words, pairs


def direct_minimum_on_quartet(tips, pairing, costs, alphabet):
    i, j, k, l = pairing
    return min(costs[tips[i], u] + costs[tips[j], u] + costs[u, v]
               + costs[tips[k], v] + costs[tips[l], v]
               for u, v in product(alphabet, repeat=2))


def verify_extrema():
    alphabet = "ACG-"
    all_pairings = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))
    unit = cost_table(alphabet)
    gap_center = cost_table(alphabet, [[int(a != b) * (1 if "-" in (a, b) else 2)
                                        for b in alphabet] for a in alphabet])
    line_metric = cost_table(alphabet, [[abs(i - j) for j in range(4)] for i in range(4)])
    checks = 0
    for costs in (unit, gap_center, line_metric):
        leaves, order, children = traverse_tree(tuple((*LEAVES, "u", "v")), EDGES)
        for tips in product(alphabet, repeat=4):
            binary_scores = tuple(direct_minimum_on_quartet(tips, p, costs, alphabet) for p in all_pairings)
            actual = parsimony(dict(zip(leaves, tips)), order, children, costs, alphabet)
            assert actual == binary_scores[0]
            m = minimum_cost(tips, costs, alphabet)
            g = maximum_cost(tips, costs, alphabet)
            assert m == min(binary_scores)
            assert g >= max(binary_scores)
            if costs == unit:
                assert g == max(binary_scores)
                assert m == len(set(tips)) - 1
            checks += 1
    assert minimum_cost("ACG", gap_center, alphabet) == 3
    assert minimum_cost("ACG", {(a, b): int(a != b) * 2 for a in "ACG" for b in "ACG"}, "ACG") == 4
    return checks


def ordinary_edit(a, b):
    prior = list(range(len(b) + 1))
    for i, x in enumerate(a, 1):
        current = [i]
        for j, y in enumerate(b, 1):
            current.append(min(prior[j] + 1, current[-1] + 1, prior[j - 1] + (x != y)))
        prior = current
    return prior[-1]


def verify_optimal_histories():
    results = []
    for history in (HISTORY_ONE, HISTORY_TWO):
        words, alignment = project(history)
        result = conditional_indices(words, alignment)
        assert len({words[x] for x in LEAVES}) == 4
        for u, v, a, b in alignment:
            assert sum(x != y for x, y in zip(a, b)) == ordinary_edit(words[u], words[v])
        assert result["trace_cost"] == 3
        assert result["conditional_cost"] == 3
        results.append(result)
    assert [(r["minimum"], r["maximum"], r["ci"], r["ri"]) for r in results] == [
        (3, 3, 1, 1), (2, 4, Fraction(2, 3), Fraction(1, 2))
    ]
    bad = dict(zip((*LEAVES, "u", "v"), ("A", "A", "C", "C", "C", "A")))
    score = conditional_indices(*project(bad))
    assert score["trace_cost"] == 5 and score["conditional_cost"] == 1
    assert score["trace_excess"] == 4 and score["maximum"] == 2
    hidden = dict(zip((*LEAVES, "u", "v"), ("-", "-", "-", "-", "A", "A")))
    score = conditional_indices(*project(hidden))
    assert score["discarded_components"] == 1 and score["trace_cost"] == 4
    assert score["conditional_cost"] == 0 and score["ci"] == score["ri"] == 1
    return results


def verify_components():
    rng = Random(20382)
    nodes = (*LEAVES, "u", "v")
    alphabet = "AC-"
    costs = cost_table(alphabet)
    edges = [(u, v) for u, v in EDGES]
    neighbors = {v: {a if b == v else b for a, b in edges if v in (a, b)} for v in nodes}
    total = 0
    for size in range(1, 9):
        for _ in range(40):
            expected = []
            for _ in range(size):
                present = {rng.choice(nodes)}
                for _ in range(rng.randint(0, 5)):
                    present.add(rng.choice(sorted(set().union(*(neighbors[v] for v in present)))))
                expected.append({v: rng.choice("AC") for v in sorted(present)})
            full = {v: "".join(col.get(v, "-") for col in expected) for v in nodes}
            words, alignments = project(full)
            actual, replay = trace_components(words, alignments, costs)
            list_of_columns = lambda cols: sorted(tuple(sorted(col.items())) for col in cols)
            assert list_of_columns(actual) == list_of_columns(expected)
            assert replay == sum(costs[col.get(u, "-"), col.get(v, "-")]
                                 for col in expected for u, v in edges)
            scores = conditional_indices(words, alignments, alphabet)
            assert 0 <= scores["minimum"] <= scores["conditional_cost"] <= scores["maximum"]
            assert scores["conditional_cost"] <= scores["trace_cost"]
            assert 0 <= scores["ci"] <= 1 and 0 <= scores["ri"] <= 1
            total += 1
    return total


def main():
    print(json.dumps({
        "state_and_topology_checks": verify_extrema(),
        "trace_histories_checked": verify_components(),
        "two_equally_optimal_histories": verify_optimal_histories(),
    }, default=str, indent=2))


if __name__ == "__main__":
    main()
