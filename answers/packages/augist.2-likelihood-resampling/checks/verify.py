"""Exact checks for gene topology probabilities and resample distribution."""
from collections import Counter
from copy import deepcopy
import json
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random

from finite import (clades, count_mass, export_blocks, load_data, normalized,
                    parse_species, score_distribution, topology_frequencies,
                    topology_probability, parse_study, study_from_file, summarize, product_row,
                    vector_function, majority_tree, export_study, unique_fields)
from bounds import event_interval, maximize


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
    assert coupled == shifted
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


def verify_composition():
    # The count semigroup in time becomes multiplication of retentions.
    for i in range(10):
        for a, b in [(F(0), F(1)), (F(2, 3), F(5, 7)), (F(1), F(1, 6))]:
            for j in range(i+1):
                assert count_mass(i, j, a*b) == sum(
                    count_mass(i, k, a) * count_mass(k, j, b) for k in range(j, i+1))
    rng = Random(17)
    for n in range(1, 6):
        tables = []
        for _ in range(n):
            rows = [tuple(F(rng.randrange(4), 3) for _ in range(4)) for _ in range(3)]
            rows.append(tuple(x/2 for x in rows[0]))
            tables.append(list(zip(rows, [F(1, 10), F(1, 5), F(3, 10), F(2, 5)])))
        exact = score_distribution(tables)
        direct = Counter()
        for block in product(*tables):
            vectors, weights = zip(*block)
            row = normalized(product_row(vectors))
            mass = F(1)
            for p in weights:
                mass *= p
            direct[row] += mass
        assert direct == exact and sum(exact.values()) == 1
        assert sum(topology_frequencies(exact, ["a", "a", "b", "c"]).values()) == 1
    impossible = score_distribution([[((1, 0), 1)], [((0, 1), 1)]])
    assert topology_frequencies(impossible, ["a", "b"]) == {None: F(1)}
    assert majority_tree("ABC", {("A", "B"): F(1, 2)}) == ["A", "B", "C"]


def verify_couplings():
    base = Path(__file__).parent
    results = {}
    for stem, first in [("example", "2/5"), ("votes", "44/125"), ("coupled", "3/5")]:
        study = study_from_file(base / (stem+".json"))
        vector = vector_function(study)
        summary = summarize(study, vector)
        assert summary["topologies"]["AB"] == first
        assert summary["zero_likelihood"] == "0"
        bounds = event_interval(study, vector, topology="AB")
        expect = ("2/5", "2/5") if stem == "example" else ("1/10", "3/5")
        assert tuple(bounds[k]["value"] for k in ("lower", "upper")) == expect
        for event, end in [({"clade": ["B", "A"]}, expect), ({}, ("0", "0"))]:
            check = event_interval(study, vector, **event)
            assert tuple(check[k]["value"] for k in ("lower", "upper")) == end
        results[stem] = dict(summary=summary, bounds=bounds)
    raw = json.loads((base / "votes.json").read_text())
    for p in (F(j, 12) for j in range(13)):
        for table in raw["loci"]:
            table[0]["weight"], table[1]["weight"] = p, 1-p
        study = parse_study(raw)
        vector = vector_function(study)
        assert F(summarize(study, vector)["topologies"]["AB"]) == 3*p*p-2*p**3
        bounds = event_interval(study, vector, "AB")
        assert F(bounds["lower"]["value"]) == max(0, (3*p-1)/2)
        assert F(bounds["upper"]["value"]) == min(1, 3*p/2)
    assert maximize([1], [([1], 0), ([1], 1)]) is None
    assert maximize([1], [([-1], -2), ([1], 2)])[:2] == (F(2), (F(2),))
    return json.loads(json.dumps(results))


def verify_inputs():
    base = json.loads(Path(__file__).with_name("example.json").read_text())

    def rejected(call):
        try:
            call()
        except ValueError:
            return
        raise AssertionError("invalid input accepted")

    for edit in [
        lambda r: r.update(joint=[]),
        lambda r: r.update(loci=[]),
        lambda r: r.update(panel=[]),
        lambda r: r["panel"][1].update(id="AB"),
        lambda r: r["panel"][1].update(tree=r["panel"][0]["tree"]),
        lambda r: r["panel"][0]["tree"].update(x="1/2"),
        lambda r: r["panel"][0]["tree"]["children"][0].update(x="3/2"),
        lambda r: r["panel"][0].update(tree={"children": ["A", "B", "C"]}),
        lambda r: r["loci"][0][0].update(gene=["a", "a"]),
        lambda r: r["loci"][0][0].update(weight=-1),
        lambda r: r["loci"][0][0].update(weight=True),
        lambda r: r["association"].pop("c"),
        lambda r: r["loci"][0].clear(),
    ]:
        trial = deepcopy(base)
        edit(trial)
        rejected(lambda: parse_study(trial))
    bad = deepcopy(base)
    bad["panel"][0]["tree"]["children"][0]["x"] = "0"
    # A boundary model has a valid exact score but no finite Mesquite duration.
    study = parse_study(bad)
    assert vector_function(study)((("a", "b"), "c"))[0] == 1
    rejected(lambda: export_study(study, 1, 1))
    rejected(lambda: unique_fields([("a", 1), ("a", 2)]))
    rejected(lambda: majority_tree("ABC", {("A", "B"): 1, ("B", "C"): 1}))
    rejected(lambda: score_distribution([[((1, 2), 1)], [((1,), 1)]]))
    rejected(lambda: event_interval(study, vector_function(study), clade=["B", "B"]))
    bad = json.loads(Path(__file__).with_name("coupled.json").read_text())
    bad["joint"][0]["genes"].pop()
    rejected(lambda: parse_study(bad))


def run():
    verify_probabilities()
    verify_resampling()
    verify_composition()
    verify_inputs()
    return verify_couplings()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable Python assertions for verification")
    result = run()
    assert result == json.loads(Path(__file__).with_name("results.json").read_text())
    print("PASS exact MSC counts, semigroup, triplets, multiple alleles and topology normalization.")
    print("PASS direct draws, zero scores, profiles, majority, couplings, endpoint certificates and input checks.")
