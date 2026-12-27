#!/usr/bin/env python3
"""Independent finite checks; never invokes Lean, Lake, or an axiom checker."""
from __future__ import annotations
import functools
import importlib.util
import itertools
import json
import math
from pathlib import Path
import random

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("fasttree", ROOT / "fasttree.py")
ft = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ft)


@functools.lru_cache(None)
def trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    first, rest = labels[0], labels[1:]
    result = []
    for mask in range(1 << len(rest)):
        left = (first,) + tuple(x for i, x in enumerate(rest) if mask >> i & 1)
        right = tuple(x for x in labels if x not in left)
        if right:
            result += [(a, b) for a in trees(left) for b in trees(right)]
    return tuple(result)


def relation(tree, n):
    cs = ft.clusters(tree)[1]
    return {(x, y, z) for x, y in itertools.combinations(range(n), 2)
            for z in range(n) if z not in (x, y)
            and any(x in c and y in c and z not in c for c in cs)}


def prefix_components(n, order):
    """BFS over each prefix, independent of the implementation's union-find."""
    graph = [set() for _ in range(n)]
    result = {frozenset([x]) for x in range(n)}
    for x, y in order:
        graph[x].add(y)
        graph[y].add(x)
        for v in range(n):
            seen, pending = {v}, [v]
            while pending:
                u = pending.pop()
                for w in graph[u] - seen:
                    seen.add(w)
                    pending.append(w)
            result.add(frozenset(seen))
    return result


def score_of_order(n, triples, order):
    cs = prefix_components(n, order)
    return {(x, y, z) for x, y, z in triples
            if any(x in c and y in c and z not in c for c in cs)}


def main():
    counts = {"family_parameters": 0, "family_literal_runs": 0,
              "family_pair_weights": 0, "reflective_source_trees": 0,
              "reflective_literal_runs": 0, "reflective_lca_weight_checks": 0,
              "exhaustive_small_reflective_tie_orders": 0, "prefix_forest_comparisons": 0,
              "invalid_inputs_rejected": 0}
    for n in range(3, 25):
        data = ft.family(n)
        labels, triples = ft.validate(data)
        assert len(labels) == 3*n+1
        q, b = math.comb(n, 3), n*(3*n+1)//2
        assert len(triples) == q+b
        witness = ft.compatible_witness(n)
        witness_cs = ft.clusters(witness)[1]
        assert all(any(x in c and y in c and z not in c for c in witness_cs)
                   for x, y, z in triples)
        for seed in range(12):
            out, tree, weights = ft.run(data, seed, bool(seed % 2))
            assert out["displayed_input_triplets"] == b
            assert out["merges"][:n] == [["a", f"x{i}", 2*n-i] for i in range(n)]
            cs = ft.clusters(tree)[1]
            assert not any(any(x in c and y in c and z not in c for c in cs)
                           for x, y, z in triples[:q])
            assert all(any(x in c and y in c and z not in c for c in cs)
                       for x, y, z in triples[q:])
            counts["family_literal_runs"] += 1
        for (x, y), weight in weights.items():
            if x == 0 and y <= n:
                expected = 2*n-(y-1)
            elif 1 <= x < y <= n:
                expected = 2*(x-1)-n+2
            elif x == 0:
                d = y-n-1
                expected = -sum(d < 2*n-i for i in range(n))
            elif x <= n < y:
                expected = -int(y-n-1 < 2*n-(x-1))
            else:
                expected = 0
            assert weight == expected
            counts["family_pair_weights"] += 1
        assert 6*q == n*(n-1)*(n-2)
        assert 2*b == n*(3*n+1)
        assert 3*(3*n+1)*(q+b) == b*(n*n+6*n+5)
        counts["family_parameters"] += 1

    for n in range(3, 7):
        for tree in trees(tuple(range(n))):
            triples = sorted(relation(tree, n))
            assert len(triples) == math.comb(n, 3)
            data = {"taxa": [str(x) for x in range(n)],
                    "triplets": [[str(x) for x in t] for t in triples]}
            for seed in range(4):
                out, recovered, weights = ft.run(data, seed, bool(seed % 2))
                assert relation(recovered, n) == set(triples)
                assert out["displayed_input_triplets"] == len(triples)
                counts["reflective_literal_runs"] += 1
            cs = ft.clusters(tree)[1]
            for (x, y), weight in weights.items():
                s = min(len(c) for c in cs if x in c and y in c)
                assert weight == n+2-2*s
                counts["reflective_lca_weight_checks"] += 1
            if n <= 4:
                groups = [[p for p in weights if weights[p] == w] for w in sorted(set(weights.values()), reverse=True)]
                for selected in itertools.product(*(itertools.permutations(g) for g in groups)):
                    order = list(itertools.chain.from_iterable(selected))
                    assert score_of_order(n, triples, order) == set(triples)
                    counts["exhaustive_small_reflective_tie_orders"] += 1
                for seed in range(3):
                    order = list(weights)
                    random.Random(seed).shuffle(order)
                    order.sort(key=lambda p: -weights[p])
                    _, recovered, _ = ft.run(data, seed)
                    leaf_clusters = {frozenset([x]) for x in range(n)}
                    assert prefix_components(n, order) == set(ft.clusters(recovered)[1]) | leaf_clusters
                    counts["prefix_forest_comparisons"] += 1
            counts["reflective_source_trees"] += 1

    good = ft.family(3)
    invalid = [
        {"taxa": ["a"], "triplets": []},
        {"taxa": ["a", "a"], "triplets": []},
        {"taxa": ["a", "b", "c"], "triplets": [["a", "b", "unknown"]]},
        {"taxa": ["a", "b", "c"], "triplets": [["a", "a", "c"]]},
        {"taxa": ["a", "b", "c"], "triplets": [["a", "b", "c"], ["b", "a", "c"]]},
        {"taxa": ["a", "b", "c", "unused"], "triplets": [["a", "b", "c"]]},
        {"taxa": good["taxa"], "triplets": "bad"},
    ]
    for data in invalid:
        try:
            ft.validate(data)
        except ValueError:
            counts["invalid_inputs_rejected"] += 1
        else:
            raise AssertionError("invalid input accepted")
    report = {"status": "passed", "lean_compilation": "not run; source-reviewed draft",
              "checks": counts,
              "limits": "Finite experiments supplement the uniform proofs; sampled tie orders do not replace the all-orders theorem."}
    (ROOT / "checks" / "verification.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
