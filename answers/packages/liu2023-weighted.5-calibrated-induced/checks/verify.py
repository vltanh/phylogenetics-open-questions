#!/usr/bin/env python3
"""Exact checks for the calibrated induced-score package."""

from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scorer import binary_trees, estimate, quartet_masses, plurality, Locus, MarkedSplit, induced_score, minimize, pair_coefficients, split_score


def quartet_labels(trees):
    taxa = frozenset("abcd")
    return {
        q: next(t for t in trees if split_score(pair_coefficients(t, taxa), taxa, frozenset(q)) == 1)
        for q in ("ab", "ac", "ad")
    }


def check_deficit_and_partial_coverage(trees):
    x = frozenset("abcdxy")
    match = 0
    misses = 0
    for tree in trees:
        for taxa in (x, frozenset("abcdy"), frozenset("abcdx"), frozenset("abcd")):
            cof = pair_coefficients(tree, taxa)
            assert all(sum(cof[i, j] for j in taxa - {i}) == 1 for i in taxa)
            for size in range(1, len(taxa)//2 + 1):
                for group in combinations(sorted(taxa), size):
                    score = split_score(cof, taxa, frozenset(group))
                    assert 1 <= score <= Q(len(taxa), 2)
                    if score == 1:
                        match += 1
                    else:
                        assert score >= Q(3, 2)
                        misses += 1
    assert match and misses

    xmask, ymask = (frozenset(x) for x in ("abcdx", "abcdy"))
    loci = (
        Locus(xmask, Q(1, 2), Q(1, 2), (MarkedSplit(frozenset("ax"), Q(1), Q(1)),
            MarkedSplit(frozenset("cd"), Q(1), Q(1)))),
        Locus(ymask, Q(1, 2), Q(1, 2), (MarkedSplit(frozenset("ab"), Q(1), Q(1)),
            MarkedSplit(frozenset("cy"), Q(1), Q(1)))),
    )
    winners, value = minimize(dict(enumerate(trees)), loci)
    assert len(winners) == 1 and value == 4
    optimum = trees[next(iter(winners))]
    coef = pair_coefficients(optimum, x)
    assert all(split_score(coef, x, frozenset(side)) == 1 for side in ("ax", "cy", "abx"))
    assert all(not frozenset("xy") <= locus.taxa for locus in loci)



def check_calibration_and_counterexamples(trees):
    taxa = frozenset("abcd")
    candidates = quartet_labels(trees)
    for η in (Q(1, 10), Q(1, 100), Q(1, 1000)):
        lower = 3*(1-η)/(3-2*η)
        u = (1 + lower) / 2
        probability = (1-2*u/3, u/3, u/3)
        marked = (1-η, Q(1), 1-η)
        folds = (Q(1, 3), Q(2, 5), Q(4, 5))
        raw = {}
        calibrated = {}
        for label, tree in candidates.items():
            raw[label] = sum(
                p * induced_score(tree, (
                    Locus(taxa, Q(1), Q(1), (MarkedSplit(frozenset(q), w, Q(1)),)),
                ))
                for q, p, w in zip(candidates, probability, marked)
            )
            calibrated[label] = sum(
                p * r * induced_score(tree, (
                    Locus(taxa, Q(1), r, (MarkedSplit(frozenset(q), w, w),)),
                ))
                for q, p, r, w in zip(candidates, probability, folds, marked)
            )
        assert min(raw, key=raw.get) == "ac" and min(calibrated, key=calibrated.get) == "ab"
        assert all(
            calibrated[label] == Q(3, 2) - probability[i]/2
            for i, label in enumerate(candidates)
        )
    for p in ((Q(1, 2), Q(1, 4), Q(1, 4)), (Q(1, 4), Q(1, 2), Q(1, 4))):
        joint = tuple(v * (1/(8*v)) for v in p)
        assert joint == (Q(1, 8),) * 3
        assert 1-sum(joint) == Q(5, 8)



def check_calibration_error():
    signed_gaps = (Q(-1, 2), Q(1, 2), Q(0))
    laws = ((Q(2, 5), Q(3, 10), Q(3, 10)), (Q(1, 2), Q(1, 4), Q(1, 4)))
    count = 0
    for law, err in product(laws, (Q(1, 50), Q(1, 10), Q(1, 3))):
        ideal = sum(p*g for p, g in zip(law, signed_gaps))
        for ratios in product((1-err, Q(1), 1+err), repeat=3):
            observed = sum(p*g*r for p, g, r in zip(law, signed_gaps, ratios))
            assert abs(observed-ideal) <= err/2
            count += 1
    assert count


def check_metadata():
    root = Path(__file__).resolve().parents[1] / "lean"
    name = "CalibratedInduced"
    palomar = root / "palomar" / name
    pattern = r"^theorem (\w+)\s+(.*?)(?= := by\n| :=\n  CalibratedInduced\.)"
    def signatures(files):
        return {k: v.split() for f in files
                for k, v in re.findall(pattern, f.read_text(), re.M | re.S)}
    src = signatures((root / name).glob("*.lean"))
    assert src == signatures([palomar / "Challenge.lean"]) == signatures([palomar / "Solution.lean"])
    expected = json.loads((palomar / "comparator.json").read_text())["theorem_names"]
    assert set(src) == {x.rsplit(".", 1)[1] for x in expected}
    manifest = json.loads((root / "lake-manifest.json").read_text())
    mathlib = next(x for x in manifest["packages"] if x["name"] == "mathlib")
    assert mathlib["rev"] == mathlib["inputRev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"


def check_sequence_rule():
    from random import Random
    base = Path(__file__).parent
    examples = json.loads((base / "example.json").read_text())
    best, value = estimate(examples)
    assert len(best) == 1 and value == 4
    assert estimate(examples, rng=Random(19)) == (best, value)
    assert estimate(examples, mix=Q(1, 32)) == (best, value)
    assert plurality([2, 2, 1], 6) == [(0, Q(1, 6)), (1, Q(1, 6))]
    assert plurality([2, 2, 1], 6, rng=Random(2)) in ([(0, Q(1, 3))], [(1, Q(1, 3))])
    assert len(estimate([dict.fromkeys("abcd", "AAA")])[0]) == 3
    mixed = [{"a":"AC", "b":"AT", "c":"TC", "d":"TT"}]
    assert len(estimate(mixed)[0]) == 2
    assert sum(quartet_masses([dict(zip("abcde", "AACCC"))]).values()) == Q(3, 5)
    for L in range(1, 6):
        for p, q in ((Q(1, 3), Q(1, 9)), (Q(1, 4), Q(0))):
            for mix in (Q(0), Q(1, 32), Q(1)):
                mass = [Q(0)] * 3
                for sites in product(range(4), repeat=L):
                    likelihood = Q(1)
                    for event in sites:
                        likelihood *= (p, q, q, 1-p-2*q)[event]
                    for out, w in plurality([sites.count(j) for j in range(3)], L, mix):
                        mass[out] += likelihood * w
                assert mass[0] > mass[1] == mass[2]


def check_panel():
    from collections import Counter
    taxa = tuple("abcdef")
    pairs = list(combinations(taxa, 2))
    masks = ["abce", "abdf", "adef", "cdef"]
    groups = ["ac", "ab", "de", "de"]
    distances = Counter()
    counts = Counter()
    for mask, side in zip(masks, groups):
        for e in combinations(mask, 2):
            counts[e] += 1
            distances[e] += int(len(set(e) & set(side)) == 1)
    first, other = [0, 1, 0, 3, 3, 2], [1, 2, 0, 3, 3, 0]
    def coef(v):
        return {e: Q(1, 2**(1+abs(v[taxa.index(e[0])] - v[taxa.index(e[1])]))) for e in pairs}
    candidates = [pair_coefficients(tree, frozenset(taxa)) for tree in binary_trees(taxa)]
    for row in (first, other):
        assert any(all(c[e] == coef(row)[e] for e in pairs) for c in candidates)
    diff = {e: coef(first)[e] - coef(other)[e] for e in pairs}
    assert sum(diff[e] * Q(distances[e], counts[e]) for e in pairs) == Q(1, 4)
    assert sum(map(abs, diff.values())) == Q(7, 4)


if __name__ == "__main__":
    trees = binary_trees(tuple("abcdxy"))
    assert len(trees) == 105
    check_deficit_and_partial_coverage(trees)
    check_calibration_and_counterexamples(binary_trees(tuple("abcd")))
    check_calibration_error()
    check_sequence_rule()
    check_panel()
    check_metadata()
    print("Induced scoring, coverage, quartet calls, population examples and Lean targets passed.")
