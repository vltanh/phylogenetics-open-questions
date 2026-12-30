"""Compare guide coverage and constrained inference against explicit quartet classes."""

import json
import sys
from collections import Counter
from itertools import permutations
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code"))

from guides import (
    encode,
    local_graph,
    solve_local,
    solve_native,
    solve_transitions,
    universe,
)
from infer import read_genes
from tagged import PackedGene, local_weight, parse
from verify import brute_score, classes, index, lca, random_tree, resolutions, sets


def rooted_splits(raw, ids):
    above = sets(raw)
    return {
        (min(a, b), max(a, b))
        for pair in raw[0]
        if pair
        for a, b in [tuple(encode(above[i], ids) for i in pair)]
    }


def independent_edges(guides, n):
    ids = {f"t{i}": i for i in range(n)}
    full = (1 << n) - 1
    graph = set()
    for text in guides:
        raw = parse(text, tagged=False)
        names = [s for s in raw[1] if s is not None]
        assert sorted(names) == sorted(ids)
        for a, b in rooted_splits(raw, ids):
            graph.add((a, b))
            other = full ^ (a | b)
            if other:
                graph.add(tuple(sorted((b, other))))
                graph.add(tuple(sorted((a, other))))
    return graph


def event_test(raw, gene):
    _, paths = index(raw)
    expected = [Counter() for _ in raw[0]]
    previous = {}
    for leaf, label in enumerate(raw[1]):
        if label is not None:
            if label in previous:
                expected[lca((previous[label], leaf), paths)][label] += 1
            previous[label] = leaf
    assert [Counter(row) for row in gene.corrections] == expected
    assert sum(map(len, gene.corrections)) + len(previous) == sum(not kids for kids in raw[0])


def check_graph(raws, classpath=None, scratch=None):
    packed = [PackedGene(*raw) for raw in raws]
    actual = list(map(classes, raws))
    taxa = universe(packed)
    ids = {s: i for i, s in enumerate(taxa)}
    guides, graph = local_graph(packed, taxa)
    assert graph == independent_edges(guides, len(taxa))
    for raw, gene in zip(raws, packed, strict=True):
        event_test(raw, gene)
        names = sets(raw)
        for u, children in enumerate(raw[0]):
            if raw[2][u] == "S":
                pair = tuple(sorted(encode(names[v], ids) for v in children))
                assert pair in graph
    feasible = []
    for topology in resolutions(taxa):
        species = parse(topology, tagged=False)
        if rooted_splits(species, ids) <= graph:
            feasible.append(brute_score(species, actual))
    score, winner = solve_local(packed)
    assert score == max(feasible) == brute_score(parse(winner, tagged=False), actual)
    transitions = [
        [[s for j, s in enumerate(taxa) if side & (1 << j)] for side in split]
        for split in graph
    ]
    assert solve_transitions(packed, transitions)[0] == score
    if classpath:
        value, native = solve_native(packed, classpath, scratch)
        solution = parse(native, tagged=False)
        assert rooted_splits(solution, ids) <= graph
        assert value == score == brute_score(solution, actual)
    return score


def examples(classpath=None, scratch=None):
    cases = [
        ["((A,B),(C,D));"],
        ["((((A,A)D,B),(C,D)),((A,C),(B,D)))D;", "(((A,B),C),D);", "((A,B),(C,E));"],
        ["((A,A)D,(B,B)D)D;", "((C,D)D,E)D;"],
        ["((A,A)D,B);", "((B,C),D);", "(C,(D,E));", "(((A,C),D),E);"],
        ["(((B,C),A),D);", "((A,B),(D,E));", "(A,((C,E),D));"],
    ]
    scores = [check_graph([parse(t) for t in case], classpath, scratch) for case in cases]
    assert scores[:3] == [1, 3, 0]
    return scores


def run():
    examples()
    rng = Random(22879)
    for _ in range(45):
        rows = []
        for j in range(3):
            names = rng.sample("ABCDE", rng.randrange(3, 6) if j else 5)
            names.extend(rng.choices(names, k=rng.randrange(1, 5)))
            rng.shuffle(names)
            rows.append(parse(random_tree(names, rng)))
        check_graph(rows)
    for _ in range(100):
        matrix = [[rng.randrange(8) for _ in range(3)] for _ in range(3)]
        a, b, c = matrix
        doubled = sum(
            a[i] * (a[i] - 1) // 2 * b[j] * b[k] + a[i] * b[j] * c[k] * (a[i] + b[j] - 2)
            for i, j, k in permutations(range(3))
        )
        for p in permutations(range(3)):
            assert 2 * local_weight(*([row[i] for i in p] for row in matrix)) == doubled
    direct = read_genes(ROOT / "examples" / "tagged.nwk")
    assert solve_local(direct)[0] == 3
    inferred_families = read_genes(
        ROOT / "examples/copies.nwk", ROOT / "examples/mapping.tsv", infer_tags=True
    )
    assert solve_local(inferred_families) == solve_local(direct)
    records = json.loads((ROOT / "examples/transitions.json").read_text())
    assert solve_transitions(direct, records)[0] == 3
    inferred = PackedGene(*parse("(((A,A),B),C);"), infer_tags=True)
    assert [v for v in inferred.tags if v] == ["S", "S", "D"]
    assert PackedGene(*parse("((A,B)D,C);")).tags[1] == "D"
    for bad in [
        "",
        "(A,B,C);",
        "(A);",
        "(A,B)U;",
        "(A,B",
        "(A,,B);",
        "((A,B),C):bad;",
        "(A,A);",
    ]:
        try:
            PackedGene(*parse(bad))
        except ValueError:
            continue
        raise AssertionError(bad)
    for bad_graph in [[[["A"], ["A", "B"]]], [[["A"], ["B"]]], [[["A"], ["F"]]]]:
        try:
            solve_transitions(direct, bad_graph)
        except ValueError:
            continue
        raise AssertionError(bad_graph)
    # Exercise a deep duplication chain in the signed pass.
    chain = PackedGene(*parse("(" * 2000 + "A" + ",A)D" * 2000 + ";"))
    assert chain.inside({"A": 0})[0] == (1, 0, 0)
    print(
        "PASS signed events, guide splits, constrained optima, permutations and boundary cases"
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    run()
