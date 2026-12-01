#!/usr/bin/env python3
"""Independent exact checks of sparse circuits, completion, and termination path."""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
import json
from pathlib import Path
import random

from complete import exact_lp_bounded, solve_complete
from model import circuit_condition, distance, matchings, weight

ROOT = Path(__file__).resolve().parent


def sparse_minors(A, support):
    r, e = len(A), len(A[0])
    out = {}
    for B in combinations(range(e), r):
        scores = [weight(A, f) for f in permutations(B)
                  if all(support[i][f[i]] for i in range(r))]
        out[B] = max(scores) if scores else None
    return out


def sparse_circuit(minors, y, rank):
    for S in combinations(range(len(y)), rank + 1):
        values = [minors[tuple(k for k in S if k != j)] for j in S]
        terms = [None if v is None else v + y[j] for v, j in zip(values, S)]
        finite = [v for v in terms if v is not None]
        # An all-minus-infinity circuit is vacuous; a sole finite maximum fails.
        if finite and finite.count(max(finite)) == 1:
            return False
    return True


def maximum_family(A, y, support=None):
    r, e = len(A), len(A[0])
    fs = [f for f in matchings(r, e)
          if support is None or all(support[i][f[i]] for i in range(r))]
    if not fs:
        return None
    scores = {f: sum((A[i][j] - y[j] for i, j in enumerate(f)), Q(0)) for f in fs}
    best = max(scores.values())
    return {f for f, v in scores.items() if v == best}


def main():
    rng = random.Random(917)
    cases = supported = boxes = circuit_checks = zero_minors = 0
    for r, e in [(1, 3), (2, 3), (2, 4), (3, 3), (3, 4)]:
        masks = range(1 << (r * e)) if r * e <= 9 else rng.sample(range(1 << (r * e)), 96)
        for mask in masks:
            cases += 1
            support = [[bool(mask & (1 << (i * e + j))) for j in range(e)] for i in range(r)]
            A = [[Q(rng.randrange(-5, 6), rng.randrange(1, 4)) for _ in range(e)] for _ in range(r)]
            if maximum_family(A, [Q(0)] * e, support) is None:
                continue
            supported += 1
            K = max(abs(v) for row in A for v in row)
            B = Q(2)
            T = -2 * r * (K + B) - 1
            completed = [[A[i][j] if support[i][j] else T for j in range(e)] for i in range(r)]
            p = sparse_minors(A, support)
            zero_minors += sum(v is None for v in p.values())
            for raw in product([-2, 0, 2], repeat=e):
                y = list(map(Q, raw))
                before = maximum_family(A, y, support)
                after = maximum_family(completed, y)
                assert before == after
                boxes += 1
                loop_free = set().union(*(set(f) for f in before)) == set(range(e))
                assert sparse_circuit(p, y, r) == loop_free
                assert circuit_condition(completed, y) == loop_free
                circuit_checks += 2

    # Exact LP path, including lineality and an inconsistent system.
    lp = exact_lp_bounded([Q(1), Q(0)], [[Q(-1), Q(0)]], [Q(-1)], [], [])
    assert lp is not None and lp[0] == 1
    assert exact_lp_bounded([Q(0)], [[Q(1)], [Q(-1)]], [Q(0), Q(-1)], [], []) is None
    result = solve_complete([[0, 0], [0, "3/2"]], 1)
    assert Q(result["optimum"]) == Q(3, 2)
    full = solve_complete([[0, "5/3"]], 2)
    assert Q(full["optimum"]) == 0
    (ROOT / "complete-fixture-result.json").write_text(json.dumps(result, indent=2) + "\n")
    summary = {
        "support_patterns_checked": cases,
        "rank_valid_patterns": supported,
        "missing_maximal_minors": zero_minors,
        "exact_optimal_assignment_family_comparisons": boxes,
        "independent_sparse_and_finite_circuit_comparisons": circuit_checks,
        "exact_lp_edge_cases": 2,
        "complete_regression_fixture": result,
        "full_rank_fixture": full,
        "verification": "All arithmetic is exact Fraction arithmetic. This Python check does not invoke Lean.",
    }
    (ROOT / "completion-results.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
