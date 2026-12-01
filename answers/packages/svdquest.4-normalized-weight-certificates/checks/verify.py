#!/usr/bin/env python3
"""Independent exact checks of extrema, global certificates, and tree signatures."""

from fractions import Fraction as F
from itertools import combinations, product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from certificate import (evaluate, normalized, quartet_profile, read_box, row_bound,
                         row_witness, solve)


def binary_trees(taxa):
    trees = [[("I0", taxon) for taxon in taxa[:3]]]
    for index, taxon in enumerate(taxa[3:], 1):
        new = []
        for edges in trees:
            for i, (a, b) in enumerate(edges):
                v = f"I{index}"
                new.append(edges[:i] + edges[i + 1:] + [(a, v), (v, b), (v, taxon)])
        trees = new
    return trees


def main():
    # Every vertex is compared to the formula.  Both numerator signs and equality
    # occur; midpoint checks provide independently selected interior scenarios.
    boxes = [([F(4), F(1), F(1)], [F(6), F(2), F(100)]),
             ([F(1), F(2), F(3)], [F(4), F(7), F(9)]),
             ([F(2), F(2), F(2)], [F(2), F(2), F(2)])]
    comparisons = 0
    for lo, hi in boxes:
        vertices = list(product(*[[a, b] for a, b in zip(lo, hi)]))
        grid = list(product(*[[a, (a + b) / 2, b] for a, b in zip(lo, hi)]))
        for a, b in product(range(3), repeat=2):
            bound = row_bound(lo, hi, a, b)
            actual = max(normalized(v)[b] - normalized(v)[a] for v in vertices)
            assert bound == actual
            assert all(normalized(v)[b] - normalized(v)[a] <= bound for v in grid)
            witness = row_witness(lo, hi, a, b)
            assert all(l <= w <= h for l, w, h in zip(lo, witness, hi))
            comparisons += len(grid)
    # Independent weight intervals would be wrong here: they forget that both
    # normalized weights share the same denominator.
    lo, hi = boxes[0]
    assert row_bound(lo, hi, 0, 1) == -F(1, 53)
    assert F(2, 7) - F(2, 53) > 0

    taxa = list("ABCDE")
    trees = binary_trees(taxa)
    quartets = list(combinations(taxa, 4))
    signatures = [quartet_profile(taxa, e, quartets) for e in trees]
    assert len(trees) == len({tuple(p) for p in signatures}) == 15

    # Two quartet coordinates keep full endpoint enumeration small. There is no
    # assumption of independent normalized weights within a row.
    lo = [boxes[0][0], boxes[1][0]]
    hi = [boxes[0][1], boxes[1][1]]
    candidates = {str(i): p[:2] for i, p in enumerate(signatures)}
    target = signatures[0][:2]
    envelope, bounds = evaluate(lo, hi, target, candidates)
    scenarios = list(product(*[list(product(*[[a, b] for a, b in zip(l, h)]))
                                for l, h in zip(lo, hi)]))
    for name, p in candidates.items():
        exhaustive = max(sum((normalized(row)[b] - normalized(row)[a]
                              for row, a, b in zip(scenario, target, p)), F(0))
                         for scenario in scenarios)
        assert bounds[name] == exhaustive
        shifted = [[x - min(row) for x in row] for row in envelope]
        delta = sum((shifted[q][j] - shifted[q][target[q]] for q, j in enumerate(p)), F(0))
        assert delta == bounds[name]
    # Different trees can share sampled quartet signatures: they must be treated
    # as a tie, rather than being silently deduplicated.
    sparse = {str(i): p[:1] for i, p in enumerate(signatures)}
    _, sparse_bounds = evaluate(lo[:1], hi[:1], target[:1], sparse)
    same_signature = [name for name, p in sparse.items() if name != "0" and p == target[:1]]
    assert same_signature
    assert all(sparse_bounds[name] == 0 for name in same_signature)

    data = json.loads((ROOT / "example.json").read_text())
    report = solve(data)
    assert report["robust_unique"]
    assert report["candidate_count"] == 15
    example_lo, example_hi = read_box(data)
    weak = json.loads(json.dumps(data))
    weak["intervals"] = [[["1", "10"] for _ in range(3)] for _ in quartets]
    weak_report = solve(weak)
    assert not weak_report["robust_optimal_allowing_ties"]
    assert F(weak_report["maximum_rival_advantage"]) > 0
    scenario = [[F(x) for x in row] for row in weak_report["attaining_evidence_scenario"]]
    assert all(F(1) <= x <= F(10) for row in scenario for x in row)

    reciprocal = json.loads(json.dumps(data))
    reciprocal["transform"] = {"kind": "reciprocal", "offset": "1/2"}
    reciprocal["intervals"] = [[[str(1 / h - F(1, 2)), str(1 / l - F(1, 2))]
                                for l, h in zip(lrow, hrow)]
                               for lrow, hrow in zip(example_lo, example_hi)]
    # Re-scale evidence so all inverse scores are nonnegative, preserving weights.
    for row in reciprocal["intervals"]:
        for interval in row:
            interval[:] = [str((F(x) + F(1, 2)) * 10 - F(1, 2)) for x in interval]
    rreport = solve(reciprocal)
    assert rreport["candidate_worst_advantages"] == report["candidate_worst_advantages"]
    assert rreport["robust_unique"]
    print(f"PASS: {comparisons} rational row checks; 15 five-taxon trees; "
          f"{len(scenarios)} product scenarios; tie and counterexample witnesses; reciprocal adapter.")


if __name__ == "__main__":
    main()
