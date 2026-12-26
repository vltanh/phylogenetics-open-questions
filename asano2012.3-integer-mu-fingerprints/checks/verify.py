#!/usr/bin/env python3
"""Independent exact checks; these are evidence, not substitutes for the proof."""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
import importlib.util
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("mu_algorithm", ROOT / "algorithm.py")
ALG = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = ALG
SPEC.loader.exec_module(ALG)


def literal_paths(network, start):
    """Enumerate vertex sequences along actual edges, independently of the DP."""
    out = []
    stack = [(start, (start,))]
    while stack:
        v, sequence = stack.pop()
        if network.marks[v] is not None:
            out.append((sequence, network.marks[v]))
        stack.extend((c, sequence + (c,)) for c in network.children[v])
    assert len(out) == len(set(out))
    return out


def literal_vectors(network, targets):
    rows = []
    for v in range(len(network.names)):
        paths = literal_paths(network, v)
        counts = Counter(label for _, label in paths)
        rows.append(tuple(counts[label] for label in targets))
    return rows


def literal_distance(a, b):
    a, b = Counter(a), Counter(b)
    return sum(abs(a[x] - b[x]) for x in a.keys() | b.keys())


def all_dags(n):
    edges = [(i, j) for i in range(n) for j in range(i)]
    for mask in range(1 << len(edges)):
        children = [[] for _ in range(n)]
        for bit, (i, j) in enumerate(edges):
            if mask >> bit & 1:
                children[i].append(j)
        marks = [None if children[i] else str(i) for i in range(n)]
        yield ALG.DAG(tuple(map(str, range(n))), tuple(map(tuple, children)), tuple(marks))


def run():
    rng = random.Random(730641)
    receipts = Counter()
    graphs = []
    for n in range(1, 6):
        for net in all_dags(n):
            graphs.append(net)
            variants = [net]
            marks = tuple(rng.choice([None, "X", "Y"]) for _ in net.names)
            variants.append(ALG.DAG(net.names, net.children, marks))
            for network in variants:
                targets = sorted(network.target_set)
                actual = literal_vectors(network, targets)
                weights = [{a: rng.randrange(17) for a in targets} for _ in range(3)]
                observed, additions = ALG.fingerprints(network, weights)
                expect = [tuple(sum(row[i] * w[a] for i, a in enumerate(targets))
                                for w in weights) for row in actual]
                assert observed == expect
                assert additions == 3 * network.edge_count
                mass, _ = ALG.scalar_sweep(network, {a: 1 for a in targets})
                assert mass == list(map(sum, actual))
                for i, row in enumerate(observed):
                    assert mass[i] <= 2**i
                    assert all(x <= 16 * mass[i] for x in row)
                    assert all(x <= 16 * 2**i for x in row)
                    receipts["vertex_path_and_bit_checks"] += 1
                receipts["marked_dag_variants"] += 1
                receipts["literal_paths_enumerated"] += sum(map(sum, actual))
    receipts["all_simple_dags_through_five_vertices"] = len(graphs)

    empty = ALG.parse_network({"nodes": []}, mode="marked")
    assert literal_vectors(empty, []) == []
    assert ALG.estimate(empty, empty)["distance_lower_bound"] == 0
    unmarked = ALG.parse_network({"nodes": [{"id": "v"}]}, mode="marked")
    assert ALG.estimate(empty, unmarked)["distance_lower_bound"] == 1
    receipts["empty_graph_checks"] = 3

    for _ in range(1600):
        first, second = rng.sample(graphs, 2)
        targets = sorted(first.target_set | second.target_set)
        av, bv = literal_vectors(first, targets), literal_vectors(second, targets)
        true = literal_distance(av, bv)
        weights = [{a: rng.randrange(4) for a in targets} for _ in range(4)]
        ah, _ = ALG.fingerprints(first, weights)
        bh, _ = ALG.fingerprints(second, weights)
        previous = abs(len(ah) - len(bh))
        for t in range(1, 5):
            a, b = [row[:t] for row in ah], [row[:t] for row in bh]
            value = ALG.distance_from_sketches(a, b)
            assert value == literal_distance(a, b)
            assert previous <= value <= true
            combined = av + bv
            hashed = a + b
            collision = any(combined[i] != combined[j] and hashed[i] == hashed[j]
                            for i, j in combinations(range(len(combined)), 2))
            assert collision or value == true
            previous = value
            receipts["distance_refinement_checks"] += 1

    for d in range(1, 4):
        vectors = list(product(range(3), repeat=d))
        for Q in range(1, 4):
            samples = list(product(range(Q), repeat=d))
            for v, u in combinations(vectors, 2):
                colliding = [w for w in samples if sum((a-b)*c for a,b,c in zip(v,u,w)) == 0]
                assert len(colliding) * Q <= Q**d
                for t in range(4):
                    assert len(colliding)**t * Q**t <= (Q**d)**t
                receipts["exact_pairwise_collision_laws"] += 1
                receipts["exact_scalar_samples"] += len(samples)

    small_graphs = [g for g in graphs if len(g.names) <= 4]
    for _ in range(64):
        first, second = rng.sample(small_graphs, 2)
        targets = sorted(first.target_set | second.target_set)
        av, bv = literal_vectors(first, targets), literal_vectors(second, targets)
        actual = literal_distance(av, bv)
        Q, t = 2, 2
        failures = bad = 0
        samples = list(product(range(Q), repeat=len(targets)))
        for pair in product(samples, repeat=t):
            weights = [dict(zip(targets, row)) for row in pair]
            ah, _ = ALG.fingerprints(first, weights)
            bh, _ = ALG.fingerprints(second, weights)
            value = ALG.distance_from_sketches(ah, bh)
            joined, image = av + bv, ah + bh
            collision = any(joined[i] != joined[j] and image[i] == image[j]
                            for i, j in combinations(range(len(joined)), 2))
            bad += collision
            failures += value != actual
            assert value <= actual
            assert collision or value == actual
        total = Q**(len(targets)*t)
        assert failures <= bad
        assert bad * Q**t <= comb(len(av)+len(bv), 2) * total
        receipts["complete_two_round_graph_laws"] += 1
        receipts["complete_two_round_graph_samples"] += total

    # Duplicate vectors are genuine multiplicities, not a set.
    first = [(1,)] * 3 + [(2,)]
    second = [(1,)] + [(2,)] * 2
    assert ALG.distance_from_sketches(first, second) == 3
    receipts["multiplicity_counterexamples"] += 1

    # A fixed modulus cannot replace the exact integers: this actual DAG has
    # two paths from node 3 to its only marked leaf, so its hash is always even.
    diamond = ALG.DAG(("leaf", "left", "right", "root"),
                      ((), (0,), (0,), (1, 2)), ("A", None, None, None))
    dv = literal_vectors(diamond, ["A"])
    assert dv[-1] == (2,)
    for weight in range(13):
        hashed, _ = ALG.scalar_sweep(diamond, {"A": weight})
        assert hashed[-1] % 2 == 0
        assert hashed[-1] == 2*weight
    receipts["fixed_modulus_obstruction_checks"] += 13

    raw = json.loads((ROOT / "example.json").read_text())
    first = ALG.parse_network(raw["first"])
    second = ALG.parse_network(raw["second"])
    report = ALG.estimate(first, second, bits=4, tolerance=Fraction(1, 1000000),
                          randbits=random.Random(17).getrandbits, trajectory=True)
    targets = sorted(first.target_set)
    true = literal_distance(literal_vectors(first, targets), literal_vectors(second, targets))
    assert report["distance_lower_bound"] == true == 4
    assert report["fingerprint_edge_additions"] == report["rounds"] * report["edges"]
    assert Fraction(report["failure_bound_exact"]) <= Fraction(1,1000000)
    assert report["max_fingerprint_bits"] <= report["certified_bit_upper_bound"]
    assert report["refinement_trajectory"] == sorted(report["refinement_trajectory"])

    invalid = [
        {"nodes": [{"id": "a", "children": ["a"]}]},
        {"nodes": [{"id": "a", "children": ["b", "b"]}, {"id": "b", "mark": "B"}]},
        {"nodes": [{"id": "a", "children": ["missing"]}]},
        {"nodes": [{"id": "a", "mark": "X"}, {"id": "a", "mark": "Y"}]},
        {"nodes": [{"id": "r", "children": ["a","b"]},
                   {"id": "a", "mark": "X"}, {"id": "b", "mark": "X"}]},
        {"nodes": [{"id": "a"}]},
    ]
    for obj in invalid:
        try:
            ALG.parse_network(obj)
        except ValueError:
            receipts["malformed_inputs_rejected"] += 1
        else:
            raise AssertionError("Malformed graph accepted")
    return {"status": "passed", "checks": dict(sorted(receipts.items())), "example": report}


if __name__ == "__main__":
    result = run()
    print(json.dumps(result, indent=2, sort_keys=True))
