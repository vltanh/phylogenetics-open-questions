"""Verify the anchored restriction identity, source tests, and explicit obstructions."""

from itertools import combinations
from pathlib import Path
from random import Random
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from mixed_graph import Network, components_and_links, edge
from outgroup import Rooted, from_outgroup, local_outgroup_candidates, rootable_taxa


def two_blob_no_outgroup():
    arcs = {(0, 1), (0, 2)}
    leaves = {}
    for i, source in enumerate((1, 2)):
        a, b, p, q, s, t = range(3 + 6 * i, 9 + 6 * i)
        arcs.update(((source, a), (source, b), (a, p), (a, q),
                     (b, p), (b, q), (p, s), (q, t)))
        leaves[f"a{i}"] = s
        leaves[f"b{i}"] = t
    return Rooted(0, leaves, frozenset(arcs))


def simple_no_outgroup():
    arcs = ((0, 2), (0, 3), (2, 1), (3, 4), (1, 5), (1, 6),
            (4, 5), (4, 6), (2, 7), (3, 7), (5, 8), (6, 9), (7, 10))
    return Rooted(0, {"a": 8, "b": 9, "c": 10}, frozenset(arcs))


def ordinary_gall():
    arcs = ((0, 1), (0, 2), (2, 3), (2, 4), (3, 4), (3, 5), (4, 6))
    return Rooted(0, {"a": 1, "b": 5, "c": 6}, frozenset(arcs))


def rooted_counterexample():
    labels = {"a": 1, "b": 8, "c": 9, "z": 7}
    first = ((0, 1), (0, 2), (2, 3), (2, 5), (3, 4), (3, 7),
             (4, 5), (4, 6), (5, 6), (6, 10), (10, 8), (10, 9))
    second = ((0, 1), (0, 3), (3, 7), (3, 10), (10, 8), (10, 9))
    return Rooted(0, labels, frozenset(first)), Rooted(0, labels, frozenset(second))


def add_pendant(network, label, rng):
    old = rng.choice(sorted(network.edges))
    a, b, direction = old
    fresh = max(max(u, v) for u, v, _ in network.edges) + 1
    edges = network.edges - {old} | {edge(a, fresh), edge(fresh, b, direction), edge(fresh, fresh + 1)}
    return Network(network.leaves | {label: fresh + 1}, frozenset(edges))


def level_of(network):
    retics = {b for a, b, d in network.edges if d}
    groups, _ = components_and_links(network.edges)
    return max(len(piece & retics) for piece, _ in groups)


def main():
    rootable_trials = 0
    identities = 0
    for graph in (two_blob_no_outgroup(), simple_no_outgroup()):
        data = graph.normalized()
        assert not rootable_taxa(data)
        assert local_outgroup_candidates(data, level_of(data)) == []
    assert level_of(two_blob_no_outgroup().normalized()) == 2
    assert level_of(simple_no_outgroup().normalized()) == 3
    assert rootable_taxa(ordinary_gall().normalized()) == ["a", "b"]

    first, second = rooted_counterexample()
    Y = {"a", "b", "c"}
    first_trinet = first.rooted_restriction(Y)
    second_trinet = second.rooted_restriction(Y)
    assert first_trinet.normalized().reticulation_count() == 0
    assert len(first_trinet.arcs) == len(second_trinet.arcs) + 6
    assert first.add_outgroup("o").normalized().reticulation_count() == 2
    image = first.add_outgroup("o").normalized().restricted(Y | {"o"})
    assert image.signature() == second.add_outgroup("o").normalized().restricted(Y | {"o"}).signature()
    assert image.signature() == first_trinet.add_outgroup("o").normalized().signature()
    assert from_outgroup(image, "o").normalized().signature() == second_trinet.normalized().signature()

    for original in (first, second, ordinary_gall(), simple_no_outgroup(), two_blob_no_outgroup()):
        augmented = original.add_outgroup("o").normalized()
        for arity in range(2, len(original.leaves) + 1):
            for group in combinations(sorted(original.leaves), arity):
                image = augmented.restricted(set(group) | {"o"})
                explicit = original.rooted_restriction(group).add_outgroup("o").normalized()
                assert image.signature() == explicit.signature()
                assert "o" in rootable_taxa(image)
                identities += 1

    rng = Random(848061)
    for original in (first, second, ordinary_gall(), simple_no_outgroup(), two_blob_no_outgroup()):
        for repetition in range(10):
            graph = original.normalized()
            for i in range(repetition % 4):
                graph = add_pendant(graph, f"x{i}", rng)
            level = level_of(graph)
            global_taxa = rootable_taxa(graph)
            assert local_outgroup_candidates(graph, level) == global_taxa
            if level <= 1:
                assert len(global_taxa) >= 2
            for label in global_taxa:
                reconstructed = from_outgroup(graph, label).add_outgroup(label).normalized()
                assert reconstructed.signature() == graph.signature()
            rootable_trials += 1

    expected = json.loads((ROOT / "examples/no-level-two-outgroup.json").read_text())
    assert Network.load(expected["network"]).signature() == two_blob_no_outgroup().normalized().signature()
    print(json.dumps({"anchored_restriction_identities": identities,
                      "rootability_recoveries": rootable_trials,
                      "rooted_counterexample_reticulation_counts": [2, 0],
                      "least_obstructed_level": 2}, indent=2))


if __name__ == "__main__":
    main()
