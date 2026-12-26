#!/usr/bin/env python3
"""Independent brute-force pruning oracle, against the output-sensitive algorithm."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb
from pathlib import Path
import json
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from quartet_signatures import (IndexedTree, Node, aggregate_patterns, equality_pattern,
                                parse_newick)


@lru_cache(None)
def shapes(n):
    if n == 1:
        return ("x",)
    values = set()
    for a in range(1, n):
        for left in shapes(a):
            for right in shapes(n - a):
                first, second = sorted((left, right))
                values.add(f"({first},{second})")
    return tuple(sorted(values))


def labelled(shape):
    counter = iter(range(shape.count("x")))
    return "".join(f"s{next(counter)}" if char == "x" else char for char in shape) + ";"


def leaves(node):
    if node.leaf:
        return [node.name]
    return leaves(node.left) + leaves(node.right)


def prune(node, selected):
    if node.leaf:
        return "tip" if node.name in selected else None
    left, right = prune(node.left, selected), prune(node.right, selected)
    if left is None:
        return right
    if right is None:
        return left
    return node.uid, left, right


def signature(pruned):
    u, left, right = pruned
    if left != "tip" and right != "tip":
        return "B", u, left[0], right[0]
    middle = right if left == "tip" else left
    bottom = middle[2] if middle[1] == "tip" else middle[1]
    return "C", u, middle[0], bottom[0]


def brute_counts(tree):
    result = Counter()
    for quartet in combinations(tree.leaves, 4):
        multiplicity = 1
        for name in quartet:
            multiplicity *= tree.leaves[name].mass
        result[signature(prune(tree.root, set(quartet)))] += multiplicity
    return result


def brute_patterns(tree, alignment, records):
    # Enumerate actual specimen quartets; use independent pruning for class key,
    # then the record's four clades only to put nucleotide slots in canonical order.
    rows = {tuple(record["key"]): Counter() for record in records}
    slots = {tuple(record["key"]): [set(leaves(tree.nodes[i])) for i in record["slots"]]
             for record in records}
    for quartet in combinations(tree.leaves, 4):
        key = signature(prune(tree.root, set(quartet)))
        ordered = [next(name for name in quartet if name in clade) for clade in slots[key]]
        for sequences in product(*(alignment[name] for name in ordered)):
            for site in range(len(sequences[0])):
                rows[key][equality_pattern(tuple(sequence[site] for sequence in sequences))] += 1
    return rows


def run():
    tested_shapes = 0
    selected_quartets = 0
    for n in range(1, 11):
        for shape in shapes(n):
            samples = {f"s{i}": 1 + (i % 3) for i in range(n)}
            tree = IndexedTree(parse_newick(labelled(shape)), samples)
            records = list(tree.signatures())
            predicted = {tuple(x["key"]): x["multiplicity"] for x in records}
            observed = brute_counts(tree)
            assert len(predicted) == len(records) == tree.count() == len(observed)
            assert predicted == dict(observed), (shape, predicted, observed)
            assert sum(predicted.values()) == sum(
                __import__("math").prod(samples[name] for name in q)
                for q in combinations(samples, 4))
            tested_shapes += 1
            selected_quartets += comb(n, 4) if n >= 4 else 0

    # All seven rows of Kubatko et al.'s supplementary table. The source's
    # eight-taxon asymmetric Newick has a typographical missing H; use the
    # described eight-taxon caterpillar (the count 70 confirms n=8).
    published = [
        ("(A,(B,(C,(D,E))));", 4),
        ("(A,((B,C),(D,E)));", 3),
        ("(A,(B,(C,(D,(E,F)))));", 10),
        ("(A,(B,((C,D),(E,F))));", 8),
        ("((A,B),((C,D),(E,F)));", 6),
        ("(((((((A,B),C),D),E),F),G),H);", 35),
        ("(((A,B),(C,D)),((E,F),(G,H)));", 15),
    ]
    for text, expected in published:
        assert IndexedTree(parse_newick(text)).count() == expected

    source_example = IndexedTree(parse_newick("(A,((B,C),(D,E)));"),
                                 {"A": 2, "B": 2, "C": 1, "D": 1, "E": 1})
    assert sorted(x["multiplicity"] for x in source_example.signatures()) == [2, 6, 8]

    rng = random.Random(20261129)
    pattern_cases = 0
    for n in range(4, 9):
        for shape in shapes(n):
            samples = {f"s{i}": 1 + (i % 2) for i in range(n)}
            tree = IndexedTree(parse_newick(labelled(shape)), samples)
            alignment = {name: ["".join(rng.choice("ACGT") for _ in range(7))
                                for _ in range(number)] for name, number in samples.items()}
            records = list(tree.signatures())
            pooled = aggregate_patterns(tree, alignment, records)
            brute = brute_patterns(tree, alignment, records)
            for record, row in zip(records, pooled):
                assert dict(Counter({k: v for k, v in row.items() if v})) == dict(brute[tuple(record["key"])]), shape
                assert sum(row.values()) == 7 * record["multiplicity"]
            pattern_cases += 1

    # Reject models outside the advertised input contract.
    rejected = 0
    for text in ("(A,B,C);", "(A,A);", "(A,B" ):
        try:
            IndexedTree(parse_newick(text))
        except ValueError:
            rejected += 1
    assert rejected == 3
    print(json.dumps({"status": "passed", "all_unlabelled_binary_shapes_through": 10,
                      "tree_shapes": tested_shapes, "brute_force_species_quartets": selected_quartets,
                      "published_table_rows": len(published), "pattern_aggregation_trees": pattern_cases,
                      "source_example_multiplicities": [2, 6, 8]}, indent=2))


if __name__ == "__main__":
    run()
