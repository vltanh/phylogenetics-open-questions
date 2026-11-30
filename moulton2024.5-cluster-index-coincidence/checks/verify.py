#!/usr/bin/env python3
"""Independent exact source-recurrence checks; no numerical tolerances."""
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path
import random
from recognize import Model, analyze


def source_rows(taxa, family):
    """The original three-case equation, independently of the implementation's combined rule."""
    cache = {}
    def rec(c, x):
        if (c, x) in cache:
            return cache[c, x]
        ch = [d for d in family if d < c and not any(d < e < c for e in family)]
        clean = {y for y in c if not any(y in d for d in ch)}
        degree = len(ch) + len(clean)
        if x not in c:
            value = Q(0)
        elif x in clean:
            value = Q(1, degree)
        else:
            value = sum((rec(d, x) for d in ch), Q(0)) / degree
        cache[c, x] = value
        return value
    return {c: {x: rec(c, x) for x in taxa} for c in family}


def all_nonempty_subsets(taxa):
    return [frozenset(c) for k in range(1, len(taxa) + 1) for c in combinations(taxa, k)]


counts = {"exhaustive_families": 0, "random_families": 0, "cluster_rows": 0,
          "positive_ranking_witnesses": 0, "cancellation_examples": 0,
          "input_regressions": 0}


def check(taxa, family, do_witness=False):
    m = Model(taxa, [list(c) for c in family])
    r = source_rows(taxa, family)
    assert m.equal_splits() == r
    for c in family:
        assert sum(r[c].values()) == 1
        assert all(v >= 0 for v in r[c].values())
        assert all(r[c][x] == 0 for x in taxa if x not in c)
    uniform = all(r[c][x] == (Q(1, len(c)) if x in c else 0)
                  for c in family for x in taxa)
    assert uniform == (m.first_failure() is None)
    counts["cluster_rows"] += len(family)
    if do_witness and not uniform and all(frozenset([x]) in family for x in taxa):
        w, x, y, p, e = m.positive_ranking_witness()
        # Independently evaluate the witness using the original source recurrence.
        pp = {z: sum((w[c] / len(c) for c in family if z in c), Q(0)) for z in taxa}
        ee = {z: sum((w[c] * r[c][z] for c in family), Q(0)) for z in taxa}
        assert p == pp and e == ee
        assert all(w[c] > 0 for c in family)
        assert pp[x] < pp[y] and ee[y] < ee[x]
        counts["positive_ranking_witnesses"] += 1


for n in range(1, 5):
    taxa = [str(i) for i in range(n)]
    subsets = all_nonempty_subsets(taxa)
    for mask in range(1, 1 << len(subsets)):
        family = [c for i, c in enumerate(subsets) if mask >> i & 1]
        check(taxa, family, do_witness=True)
        counts["exhaustive_families"] += 1

rng = random.Random(20261129)
for _ in range(400):
    taxa = [str(i) for i in range(rng.choice([5, 6, 7]))]
    subsets = all_nonempty_subsets(taxa)
    family = [c for c in subsets if len(c) == 1 or rng.random() < 0.25]
    check(taxa, family, do_witness=True)
    counts["random_families"] += 1

example = json.loads((Path(__file__).parent / "cancellation.json").read_text())
result = analyze(example)
assert not result["balanced"] and result["input_weight_scores_equal"]
assert set(result["FP"].values()) == {"3"} == set(result["ES"].values())
counts["cancellation_examples"] += 1

for bad in [
    {"taxa": [], "clusters": []},
    {"taxa": ["a", "a"], "clusters": []},
    {"taxa": ["a"], "clusters": [[]]},
    {"taxa": ["a"], "clusters": [["b"]]},
    {"taxa": ["a"], "clusters": [["a"], ["a"]]},
    {"taxa": ["a"], "clusters": [["a", "a"]]},
    {"taxa": ["a"], "clusters": [["a"]], "weights": [1.0]},
    {"taxa": ["a"], "clusters": [["a"]], "weights": []},
]:
    try:
        analyze(bad)
    except ValueError:
        counts["input_regressions"] += 1
    else:
        raise AssertionError(f"invalid input accepted: {bad}")
assert analyze({"taxa": ["a"], "clusters": []})["balanced"]
counts["input_regressions"] += 1
print(json.dumps({"status": "passed", **counts}, indent=2))
