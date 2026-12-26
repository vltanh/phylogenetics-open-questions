#!/usr/bin/env python3
"""Independent finite checks; these are neither a general proof nor Lean checking."""

import argparse
import itertools
import json
from pathlib import Path

from anchor_kernel import build, feasible, greedy, greedy_runs


def powerset(xs):
    xs = list(xs)
    for bits in range(1 << len(xs)):
        yield {x for i, x in enumerate(xs) if bits >> i & 1}


def is_independent(edges, selected):
    return all(not (a in selected and b in selected) for a, b in edges)


def graph_greedy(n, edges, order):
    neighbors = [set() for _ in range(n)]
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    chosen = set()
    decisions = []
    for v in order:
        take = not (neighbors[v] & chosen)
        decisions.append(take)
        if take:
            chosen.add(v)
    return decisions


def witness(instance, selected):
    """The manuscript's explicit witness, independent of the DAG feasibility code."""
    columns = []
    for v in range(instance.n):
        columns += [[1 if v in selected else 0], [1 if v in selected else 2]]
    for a, b in instance.edges:
        for u, v in ((a, b), (b, a)):
            columns.append([1 if u in selected else 0, 1 if v in selected else 2])
    assert len(columns) == len(instance.sequences)
    for seq, cols in zip(instance.sequences, columns):
        assert len(seq) == len(cols)
        assert all(0 <= c <= 2 for c in cols)
        assert all(a < b for a, b in zip(cols, cols[1:]))
    requested = instance.anchors[:instance.prefix_length]
    requested += [a for v, a in zip(instance.order,
                    instance.anchors[instance.prefix_length:]) if v in selected]
    for a in requested:
        assert columns[a.sequence1][a.position1] == columns[a.sequence2][a.position2]


def check(max_n):
    totals = dict(graphs=0, subset_consistency_checks=0, three_column_witnesses=0,
                  complete_greedy_runs=0, prefix_decisions=0, vertex_decisions=0)
    for n in range(max_n + 1):
        pairs = list(itertools.combinations(range(n), 2))
        for selected_edges in powerset(pairs):
            edges = sorted(selected_edges)
            instance = build(n, edges)
            m = len(edges)
            assert len(instance.sequences) == 2 * n + 2 * m
            assert sum(map(len, instance.sequences)) == 2 * n + 4 * m
            assert instance.prefix_length == 4 * m
            assert len(instance.anchors) == n + 4 * m
            assert all(a.length == 1 for a in instance.anchors)
            assert all(len(s) <= 2 and set(s) <= {"A"} for s in instance.sequences)
            assert [a.weight for a in instance.anchors] == list(range(n + 4 * m, 0, -1))
            sequence_pairs = [tuple(sorted((a.sequence1, a.sequence2))) for a in instance.anchors]
            assert len(sequence_pairs) == len(set(sequence_pairs))
            prefix = instance.anchors[:instance.prefix_length]
            candidates = instance.anchors[instance.prefix_length:]
            for selected in powerset(range(n)):
                actual = feasible(instance.sequences, prefix + [candidates[v] for v in selected])
                expected = is_independent(edges, selected)
                assert actual == expected, (n, edges, selected)
                totals["subset_consistency_checks"] += 1
                if expected:
                    witness(instance, selected)
                    totals["three_column_witnesses"] += 1
            if n <= 4:
                orders = itertools.permutations(range(n))
            else:
                degree = [sum(v in e for e in edges) for v in range(n)]
                orders = {tuple(range(n)), tuple(reversed(range(n))),
                          tuple(sorted(range(n), key=lambda v: (degree[v], v)))}
            for order in orders:
                ordered = build(n, edges, order)
                decisions, accepted = greedy(ordered)
                fast, chosen, rounds = greedy_runs(ordered)
                assert fast == decisions and chosen == accepted
                assert rounds == len(list(itertools.groupby(decisions)))
                assert all(decisions[:ordered.prefix_length]), (n, edges, order)
                assert decisions[ordered.prefix_length:] == graph_greedy(n, edges, order)
                totals["complete_greedy_runs"] += 1
                totals["prefix_decisions"] += ordered.prefix_length
                totals["vertex_decisions"] += n
            totals["graphs"] += 1
    return totals


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=5)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = {"max_n": args.max_n, **check(args.max_n), "status": "PASS",
              "method": "literal residue union-find plus quotient DAG; separate 3-column witnesses",
              "decision_runs": "verified against sequential scan"}
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
