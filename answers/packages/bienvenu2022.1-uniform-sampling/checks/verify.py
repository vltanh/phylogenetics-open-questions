#!/usr/bin/env python3
"""Independent finite checks.  These are not a Lean kernel verification."""

from __future__ import annotations
import itertools
import json
import math
import pathlib
import random
import sys
from collections import Counter

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from uniform_tc import Counts, Network, decode, encode, literal_prefix_valid, permutation_rank, permutation_unrank, subset_rank, subset_unrank, word_data


def direct_words(q, k, d):
    """Enumerate from the literal prefix definition, without recurrence (13)."""
    for longs in itertools.combinations(range(q), k):
        total = [d + 1 if i in longs else 2 for i in range(q)]
        raw = [0] * q
        effective = [0 if i in longs else d - 1 for i in range(q)]
        def visit(prefix):
            if len(prefix) == sum(total):
                yield tuple(prefix)
                return
            for i in range(q):
                if raw[i] == total[i]:
                    continue
                raw[i] += 1
                effective[i] += 1
                if all(effective[a] <= d - 2 or all(effective[a] >= effective[b] for b in range(a + 1, q)) for a in range(q)):
                    yield from visit(prefix + [i + 1])
                raw[i] -= 1
                effective[i] -= 1
        yield from visit([])


def literal_binary_graphs(n, k):
    """All topologically ordered raw DAGs at a tiny size, no word encoding.

    Root is 0, sinks have the final n IDs; every possible placement of internal
    reticulations is considered.  Topological labels are removed by an actual
    graph invariant.  Every DAG has some such ordering, so this covers the class.
    """
    vertices = 2 * n + 2 * k
    internal = range(1, vertices - n)
    leaves = tuple((v, v - (vertices - n) + 1) for v in range(vertices - n, vertices))
    output = set()
    for retics in itertools.combinations(internal, k):
        retics = set(retics)
        indegree = [0] + [2 if v in retics else 1 for v in range(1, vertices)]
        outdegree = [1] + [1 if v in retics else 2 for v in internal] + [0] * n
        targets = [list(itertools.combinations(range(v + 1, vertices), outdegree[v])) for v in range(vertices)]
        def fill(v, edges, used):
            if v == vertices:
                if used != indegree:
                    return
                network = Network(0, tuple(edges), leaves)
                try:
                    network.validate(2)
                except ValueError:
                    return
                output.add(network.canonical())
                return
            if v and used[v] != indegree[v]:
                return
            for children in targets[v]:
                if any(used[w] >= indegree[w] for w in children):
                    continue
                if children and all(w in retics for w in children):
                    continue
                for w in children:
                    used[w] += 1
                fill(v + 1, edges + [(v, w) for w in children], used)
                for w in children:
                    used[w] -= 1
        fill(0, [], [0] * vertices)
    return output


def main():
    report = {"status": "passed", "check_runs_lean": False}
    subset_cases = 0
    for size in range(9):
        for k in range(size + 1):
            for rank, subset in enumerate(itertools.combinations(range(size), k)):
                assert subset_unrank(size, k, rank) == subset
                assert subset_rank(size, subset) == rank
                subset_cases += 1
    report["subset_roundtrips"] = subset_cases

    word_cases = 0
    for d, maximum in [(2, 4), (3, 3), (4, 2), (5, 2)]:
        for q in range(maximum + 1):
            table = Counts(q + 1, d)
            for k in range(q + 1):
                expected = set(direct_words(q, k, d))
                actual = {table.unrank(k, r) for r in range(table.words(k))}
                assert expected == actual, (d, q, k)
                for rank in range(table.words(k)):
                    word = table.unrank(k, rank)
                    assert literal_prefix_valid(word, d)
                    assert table.rank(word) == (k, rank)
                    word_data(word, d)
                    word_cases += 1
    report["literal_word_rank_roundtrips"] = word_cases

    # Exact graph fibres for EVERY code and leaf permutation at these sizes.
    graph_codes = graph_classes = inverse_cases = 0
    tiny_classes = {}
    for d, maximum in [(2, 4), (3, 4), (4, 3)]:
        for n in range(1, maximum + 1):
            table = Counts(n, d)
            for k in range(n):
                fibres = Counter()
                representative = {}
                for word_rank in range(table.words(k)):
                    word = table.unrank(k, word_rank)
                    for p in itertools.permutations(range(1, n + 1)):
                        network, choices = decode(word, p, d)
                        assert network.validate(d) == (n, k)
                        assert len(choices) == n - k - 1
                        assert encode(network, choices, d) == (word, p)
                        key = network.canonical()
                        fibres[key] += 1
                        representative[key] = network
                        graph_codes += 1
                assert len(fibres) == table.networks(k)
                assert set(fibres.values()) == {1 << (n - k - 1)}
                graph_classes += len(fibres)
                if d == 2 and n <= 3 and k <= 1:
                    tiny_classes[n, k] = set(fibres)
                # Exercise the opposite inverse on actual graph objects and ALL
                # free choices, not just the choices returned by the decoder.
                if n <= 3:
                    for network in representative.values():
                        children, parents = network.adjacency()
                        free = [v for v in children if len(children[v]) == 2 and all(len(parents[w]) == 1 for w in children[v])]
                        for values in itertools.product(*(children[v] for v in free)):
                            word, p = encode(network, dict(zip(free, values)), d)
                            rebuilt, choices = decode(word, p, d)
                            assert rebuilt.canonical() == network.canonical()
                            assert literal_prefix_valid(word, d)
                            inverse_cases += 1
    report.update(graph_codes=graph_codes, graph_isomorphism_classes=graph_classes,
                  opposite_graph_inverse_cases=inverse_cases)

    literal_dag_classes = 0
    for n, k in [(1, 0), (2, 0), (2, 1), (3, 0), (3, 1)]:
        graphs = literal_binary_graphs(n, k)
        assert graphs == tiny_classes[n, k], (n, k, len(graphs))
        literal_dag_classes += len(graphs)
    report["independent_raw_DAG_classes"] = literal_dag_classes

    # Published tables and trees are independent numerical checks.
    published = {
        1: [1], 2: [1, 2], 3: [3, 21, 42], 4: [15, 228, 1272, 2544],
        5: [105, 2805, 30300, 154500, 309000],
    }
    for n, expected in published.items():
        assert [Counts(n).networks(k) for k in range(n)] == expected
    for n in range(1, 30):
        assert Counts(n, cap=0).networks(0) == math.prod(range(1, 2 * n - 2, 2))
    report["published_count_rows"] = len(published)

    rng = random.Random(20261129)
    random_cases = 0
    for d in [2, 3, 5, 11]:
        for n in [2, 3, 7, 20, 50]:
            table = Counts(n, d)
            for k in sorted({0, 1, n // 2, n - 1}):
                for _ in range(4):
                    rank = rng.randrange(table.words(k))
                    word = table.unrank(k, rank)
                    assert table.rank(word) == (k, rank)
                    p = permutation_unrank(n, rng.randrange(math.factorial(n)))
                    assert permutation_unrank(n, permutation_rank(p)) == p
                    network, choices = decode(word, p, d)
                    assert network.validate(d) == (n, k)
                    assert encode(network, choices, d) == (word, p)
                    network.canonical()
                    random_cases += 1
            for _ in range(4):
                assert table.sample_any(3, 2, rng.randrange).validate(d)[0] == n
    report["larger_rank_graph_roundtrips"] = random_cases

    # Exact algebra of the variable-reticulation mixture, including activity 0.
    mixture_cases = 0
    for n in range(1, 15):
        table = Counts(n)
        for a, b in [(0, 1), (1, 1), (2, 3), (3, 2)]:
            for k in range(n):
                weight = (1 << k) * table.words(k) * a**k * b**(n - 1 - k)
                assert math.factorial(n) * weight == (1 << (n - 1)) * table.networks(k) * a**k * b**(n - 1 - k)
                mixture_cases += 1
    report["exact_mixture_weight_identities"] = mixture_cases
    print(json.dumps(report, indent=2))
    (ROOT / "checks" / "verification.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
