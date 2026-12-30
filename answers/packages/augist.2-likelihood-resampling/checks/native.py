"""Generate synthetic NEXUS studies, then compare the release log with rational scores."""
from collections import Counter
from copy import deepcopy
from fractions import Fraction as F
import json
from math import log, isclose
from pathlib import Path
from random import Random
import sys

from finite import (export_study, parse_study, product_row, sample, study_from_file,
                    vector_function)

HERE = Path(__file__).resolve().parent


def inputs():
    yield study_from_file(HERE / "example.json"), 5, 28
    yield study_from_file(HERE / "coupled.json"), 11, 4
    # Equal votes across opposing trees give no proper majority clade.
    example = json.loads((HERE / "example.json").read_text())
    left, right = [x["gene"] for x in example["loci"][0]]
    del example["loci"]
    example["joint"] = [{"genes": [left, right], "weight": 1}]
    yield parse_study(example), 3, 1
    # Profiling includes an alternative length and a reversed duplicate.
    example["panel"].extend([
        {"id": "AB", "tree": {"children": ["C", {"children": ["B", "A"], "x": "1/2"}]}},
        {"id": "AB", "tree": {"children": [{"children": ["A", "B"], "x": "1/4"}, "C"]}},
    ])
    yield parse_study(example), 4, 1
    # One topology wins a majority of blocks but a minority of the stored trees.
    example["joint"] = [{"genes": [left, left], "weight": 3},
                        {"genes": [right, [["b", "c"], "a"]], "weight": 2}]
    yield parse_study(example), 5, 3
    study = {
        "association": {"a_1": "A", "a_2": "A", "b": "B", "c": "C", "d": "D"},
        "panel": [
            {"id": "AB", "tree": {"children": [
                {"children": [{"tip": "A", "x": "2/3"}, "B"], "x": "1/2"},
                {"children": ["C", "D"], "x": "1/4"}]}},
            {"id": "AC", "tree": {"children": [
                {"children": [{"tip": "A", "x": "1/3"}, "C"], "x": "3/5"},
                {"children": ["B", "D"], "x": "2/9"}]}},
        ],
        "loci": [
            [{"gene": [[["a_1", "a_2"], "b"], ["c", "d"]], "weight": 1},
             {"gene": [[["a_1", "c"], "a_2"], ["b", "d"]], "weight": 1}],
            [{"gene": [["a_2", "c"], "b"], "weight": 1}],
        ],
    }
    yield parse_study(study), 7, 31
    star = deepcopy(example)
    star["panel"] = star["panel"][:3]
    for item in star["panel"]:
        item["tree"]["children"][0]["x"] = 1
    yield parse_study(star), 2, 12


def expected(study, repetitions, seed):
    vector = vector_function(study)
    rng = Random(seed)
    scores = {}
    votes = {}
    support = Counter()
    for r in range(1, repetitions + 1):
        block = sample(study.loci, study.joint, rng)
        row = product_row(tuple(map(vector, block)))
        winning = {}
        for i, ((name, _), score) in enumerate(zip(study.panel, row, strict=True), 1):
            scores[r, i] = log(score.numerator) - log(score.denominator)
            if score == max(row):
                winning.setdefault(name, set()).add(i)
        for name, models in winning.items():
            votes[r, name] = models, len(winning)
            for group in study.clade_map[name]:
                support[group] += F(1, len(winning) * repetitions)
    return scores, votes, {g: x for g, x in support.items() if x > F(1, 2)}


def validate(lines, study, n, seed):
    scores, votes, groups = expected(study, n, seed)
    seen = consensus = False
    for line in lines:
        if line.startswith("AUGIST inputs "):
            assert not seen and line.split()[2:] == ["2", "SpeciesTaxa", "1", str(n)]
            seen = True
        if line.startswith("SCORE "):
            _, rep, model, value = line.split()
            target = scores.pop((int(rep), int(model)))
            assert isclose(float(value), target, rel_tol=0, abs_tol=1e-10), (line, target)
        if line.startswith("VOTE "):
            _, _, rep, _, model, _, ties, share = line.split()
            name = study.panel[int(model)-1][0]
            models, count = votes.pop((int(rep), name))
            assert int(model) in models and int(ties) == count and float(share) == 1/count
        if line.startswith("CONSENSUS "):
            assert not consensus
            consensus = True
        if line.startswith("CLADE "):
            _, labels, freq = line.split()
            support = groups.pop(tuple(sorted(labels.split(","))))
            assert isclose(float(freq), float(support), rel_tol=0, abs_tol=1e-12)
    assert seen and consensus and not scores and not votes and not groups, (scores, votes, groups)


def main(folder):
    bundle = list(inputs())
    log_file = folder / "native.log"
    if not log_file.exists():
        for i, args in enumerate(bundle):
            with (folder / f"fixture{i}.nex").open("x", encoding="utf-8") as out:
                out.write(export_study(*args))
        return
    text = log_file.read_text(encoding="utf-8")
    assert "Mesquite version 4.03 (build 1133)" in text
    sections = text.split("\nINPUT ")[1:]
    for i, (raw, args) in enumerate(zip(sections, bundle, strict=True)):
        label, *lines = raw.splitlines()
        assert label == str(i)
        validate(lines, *args)
    scores, votes, groups = expected(*bundle[4])
    assert scores and groups == {("A", "B"): F(3, 5)} and len(votes) == 7
    print("PASS native Mesquite import, hiring, scores, profiles, stored weights and weighted consensus.")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
