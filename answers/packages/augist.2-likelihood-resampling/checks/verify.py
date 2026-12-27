"""Exact checks for gene topology probabilities and resample distribution."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path

from finite import (clades, count_mass, export_blocks, load_data, normalized,
                    parse_species, score_distribution, topology_frequencies,
                    topology_probability)


def all_genes(names):
    if len(names) == 1:
        return [names[0]]
    trees = []
    for mask in range(1, (1 << len(names)) - 1, 2):
        left = [n for i, n in enumerate(names) if mask & (1 << i)]
        right = [n for i, n in enumerate(names) if not mask & (1 << i)]
        trees.extend(product(all_genes(left), all_genes(right)))
    return trees


def verify_probabilities():
    for x in (F(0), F(1, 29), F(1, 2), F(1)):
        for i in range(8):
            mass = [count_mass(i, j, x) for j in range(i + 1)]
            assert min(mass) >= 0 and sum(mass) == 1

    species = parse_species({"children": [{"children": ["A", "B"], "x": "1/2"}, "C"]})
    assert topology_probability(species, (("a", "b"), "c"), dict(a="A", b="B", c="C")) == F(2, 3)
    assert topology_probability(species, (("a", "c"), "b"), dict(a="A", b="B", c="C")) == F(1, 6)
    pair = parse_species({"children": [{"tip": "A", "x": "1/2"}, "B"]})
    assert topology_probability(pair, (("a", "b"), "c"), dict(a="A", b="A", c="B")) == F(2, 3)
    quartet = parse_species({"children": [{"children": ["A", "B"], "x": "1/2"},
                                          {"children": ["C", "D"], "x": "2/3"}]})
    for names, association in [
        ("abcd", dict(a="A", b="B", c="C", d="D")),
        ("abc", dict(a="A", b="B", c="C")),
        ("abcde", dict(a="A", b="A", c="B", d="C", e="D")),
    ]:
        assert sum(topology_probability(quartet, g, association) for g in all_genes(names)) == 1


def verify_resampling():
    path = Path(__file__).with_name("example.json")
    species, association, loci, shape = load_data(path)
    panel = [label for label, _ in species]
    assert shape["AB"] == clades(species[0][1]) == {("A", "B")}
    tables = [[(tuple(topology_probability(model, g, association) for _, model in species), p)
               for g, p in locus] for locus in loci]
    sol = score_distribution(tables)
    direct = Counter()
    for left, right in product(*tables):
        direct[normalized(tuple(a * b for a, b in zip(left[0], right[0], strict=True)))] += left[1] * right[1]
    expected = {"AB": F(2, 5), "AC": F(3, 5)}
    assert sol == direct and topology_frequencies(sol, panel) == expected
    # Identical locus marginals, different dependence in the paired draws.
    a, b = (x[0] for x in tables[0])
    a_sq = normalized(tuple(x * x for x in a))
    b_sq = normalized(tuple(x * x for x in b))
    ab = normalized(tuple(x * y for x, y in zip(a, b, strict=True)))
    coupled = topology_frequencies({a_sq: F(2, 5), b_sq: F(3, 5)}, panel)
    shifted = topology_frequencies({ab: F(4, 5), b_sq: F(1, 5)}, panel)
    assert coupled == shifted  # Uniform tie mass gives the same two-way winner marginal in this two-locus case.
    # With three loci, joint coupling changes support even under uniform ties.
    patterns = [
        (F(2, 5), (a, a, a)), (F(3, 5), (b, b, b)),
    ]
    dispersed = [
        (F(1, 5), (a, a, b)), (F(1, 5), (a, b, a)), (F(1, 5), (b, a, a)), (F(2, 5), (b, b, b)),
    ]

    def joint_frequencies(rows):
        scores = Counter()
        for weight, triple in rows:
            vector = tuple(x * y * z for x, y, z in zip(*triple, strict=True))
            scores[normalized(vector)] += weight
        return topology_frequencies(scores, panel)

    assert joint_frequencies(patterns)["AB"] == F(2, 5)
    assert joint_frequencies(dispersed)["AB"] == F(3, 5)
    assert topology_frequencies({(F(1), F(1), F(1)): F(1)}, ["AB", "AB", "AC"]) == {
        "AB": F(1, 2), "AC": F(1, 2)}
    assert topology_frequencies({(F(0), F(0)): F(1)}, ["AB", "AC"]) == {None: F(1)}
    exported = export_blocks(["A", "B", "C"], association, loci, 7, 28)
    assert exported.count("BEGIN TREES;") == 7
    assert exported.count("[&R]") == 14
    assert exported == export_blocks(["A", "B", "C"], association, loci, 7, 28)


if __name__ == "__main__":
    verify_probabilities()
    verify_resampling()
    print("Exact lineage count normalization, triplets, multiple alleles, and up to five sampled gene labels passed.")
    print("Exact resampling matched direct enumeration; topology ties, dependence and NEXUS replicates passed.")
