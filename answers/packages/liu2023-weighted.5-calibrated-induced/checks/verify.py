#!/usr/bin/env python3
"""Exact checks for the calibrated induced-score package."""

from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scorer import Locus, MarkedSplit, induced_score, minimize, pair_coefficients, split_score


def binary_trees(labels):
    """Enumerate labeled unrooted binary trees by insertion on each edge."""
    center = ("internal", 0)
    states = [{center: set(labels[:3]), **{leaf: {center} for leaf in labels[:3]}}]
    for i, leaf in enumerate(labels[3:], start=1):
        branch = ("internal", i)
        new = []
        for tree in states:
            edges = {frozenset((a, b)) for a, nbrs in tree.items() for b in nbrs}
            for a, b in edges:
                copy = {node: set(nbrs) for node, nbrs in tree.items()}
                copy[a].remove(b)
                copy[b].remove(a)
                copy[a].add(branch)
                copy[b].add(branch)
                copy[branch] = {a, b, leaf}
                copy[leaf] = {branch}
                new.append(copy)
        states = new
    return states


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
    print(f"{match} displayed and {misses} missing split instances checked")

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
    print("The two incomplete masks have a unique optimum among all 105 six-taxon trees")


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
    print("Three arbitrarily small-support reversal scales and exact correction verified")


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
    print(f"{count} exact conditional calibration perturbations checked")


def check_metadata():
    root = Path(__file__).resolve().parents[1] / "lean"
    name = "CalibratedInduced"
    palomar = root / "palomar" / name
    sources = [root / name / "Main.lean", palomar / "Challenge.lean", palomar / "Solution.lean"]
    pattern = r"^theorem (\w+)([\s\S]*?)(?= :=)"
    signatures = [dict(re.findall(pattern, f.read_text(), re.M)) for f in sources]
    assert signatures[0] == signatures[1] == signatures[2]
    expected = json.loads((palomar / "comparator.json").read_text())["theorem_names"]
    assert set(signatures[0]) == {x.rsplit(".", 1)[1] for x in expected}
    m = json.loads((root / "lake-manifest.json").read_text())
    mathlib = next(x for x in m["packages"] if x["name"] == "mathlib")
    assert mathlib["rev"] == mathlib["inputRev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    print(f"{len(expected)} matching Lean theorem statements and their dependency pin checked")


if __name__ == "__main__":
    trees = binary_trees(tuple("abcdxy"))
    assert len(trees) == 105
    check_deficit_and_partial_coverage(trees)
    check_calibration_and_counterexamples(binary_trees(tuple("abcd")))
    check_calibration_error()
    check_metadata()
