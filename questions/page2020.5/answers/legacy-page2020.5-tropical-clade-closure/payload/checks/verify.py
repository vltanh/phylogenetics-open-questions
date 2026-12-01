#!/usr/bin/env python3
"""Independent exact checks; these are evidence, not a substitute for the proofs."""

from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path
import random

from clades import (clade_query, closed_sets, closure, encode, height, is_clade,
                    matrix, separation, tropical, validate)


def subsets(n):
    for mask in range(1 << n):
        yield frozenset(i for i in range(n) if mask >> i & 1)


def binary_trees(leaves):
    leaves = frozenset(leaves)
    if len(leaves) == 1:
        yield next(iter(leaves))
        return
    anchor = min(leaves)
    rest = sorted(leaves - {anchor})
    for mask in range(1 << len(rest)):
        A = frozenset({anchor} | {x for k, x in enumerate(rest) if mask >> k & 1})
        B = leaves - A
        if not B:
            continue
        for a in binary_trees(A):
            for b in binary_trees(B):
                yield (a, b)


def tree_matrix(tree, n, rng=None):
    u = [[Q(0) for _ in range(n)] for _ in range(n)]

    def go(t):
        if isinstance(t, int):
            return {t}, 0
        A, hA = go(t[0])
        B, hB = go(t[1])
        h = max(hA, hB) + (rng.randint(1, 5) if rng else 1)
        for a in A:
            for b in B:
                u[a][b] = u[b][a] = Q(2*h)
        return A | B, h

    go(tree)
    return matrix(u)


def line_parameters(u, v):
    """All coordinate-order events, not merely same-coordinate tropical bends."""
    pairs = list(combinations(range(len(u)), 2))
    E = sorted({u[a][b] - v[c][d] for a, b in pairs for c, d in pairs})
    return [E[0] - 1, E[-1] + 1] + E + [(a+b)/2 for a, b in zip(E, E[1:])]


def all_input_intersections(sample):
    n = len(sample[0])
    systems = [[C for C in subsets(n) if is_clade(u, C)] for u in sample]
    result = set()
    for choices in product(*systems):
        result.add(frozenset.intersection(*choices))
    return result


def main():
    counts = {}
    # Exhaustive two-generator check, including endpoint topology and all degeneracies.
    trees = [tree_matrix(t, 4) for t in binary_trees(range(4))]
    trees.append(matrix([[0 if a == b else 2 for b in range(4)] for a in range(4)]))
    candidates = [C for C in subsets(4) if 2 <= len(C) < 4]
    pairs_tested = margins_tested = events_tested = 0
    for u, v in product(trees, repeat=2):
        sample = (u, v)
        ts = line_parameters(u, v)
        points = [tropical(sample, (Q(0), t)) for t in ts]
        seen = {C for C in subsets(4) if any(is_clade(w, C) for w in points)}
        enumerated = set(closed_sets(sample))
        assert seen == enumerated == all_input_intersections(sample)
        for C in candidates:
            ans = clade_query(sample, C)
            assert ans["margin"] == max(separation(w, C) for w in points)
            assert ans["realizable"] == (C in seen)
            assert height(ans["witness"], C) == 0
            if ans["obstruction"]:
                assert all(row["distance"] <= row["height"]
                           for row in ans["obstruction"]["bounds"])
            margins_tested += 1
        pairs_tested += 1
        events_tested += len(ts)
    counts["two_tree_pairs"] = pairs_tested
    counts["exact_line_event_points"] = events_tested
    counts["global_margin_comparisons"] = margins_tested

    # Three-generator cases: independently intersect directly recognized input clades.
    rng = random.Random(20261129)
    systems_tested = closure_laws = dominance_checks = 0
    for n in range(3, 7):
        topologies = list(binary_trees(range(n)))
        for _ in range(12):
            sample = tuple(tree_matrix(rng.choice(topologies), n, rng) for _ in range(3))
            validate(sample)
            closed = set(closed_sets(sample))
            assert closed == all_input_intersections(sample)
            universe = list(subsets(n))
            for C in universe:
                K = closure(sample, C)
                assert C <= K and closure(sample, K) == K
                for D in universe:
                    if C <= D:
                        assert K <= closure(sample, D)
                        closure_laws += 1
                if 2 <= len(C) < n:
                    ans = clade_query(sample, C)
                    assert ans["realizable"] == (C in closed)
                    z = ans["witness"]
                    for _ in range(4):
                        weights = tuple(Q(rng.randint(-15, 15), 3) for _ in sample)
                        w = tropical(sample, weights)
                        H = height(w, C)
                        assert all(w[a][b] - H <= z[a][b] for a, b in combinations(range(n), 2))
                        assert separation(w, C) <= ans["margin"]
                        dominance_checks += 1
            systems_tested += 1
    counts["three_tree_systems"] = systems_tested
    counts["closure_monotonicity_checks"] = closure_laws
    counts["exact_dominance_checks"] = dominance_checks

    # Sharp universal construction and arbitrary positive binary coatom refinements.
    universal_cases = 0
    refined_cases = 0
    for n in range(3, 10):
        sample = tuple(matrix([[0 if a == b else (2 if a == i or b == i else 1)
                               for b in range(n)] for a in range(n)]) for i in range(n))
        assert len(list(closed_sets(sample))) == 2**n
        assert sum(2 <= len(C) < n for C in closed_sets(sample)) == 2**n - n - 2
        for C in subsets(n):
            weights = tuple(Q(-1 if i in C else 0) for i in range(n))
            w = tropical(sample, weights)
            assert all(w[a][b] == (1 if a in C and b in C else 2)
                       for a, b in combinations(range(n), 2))
            universal_cases += 1
        binary_sample = []
        for i in range(n):
            remaining = [x for x in range(n) if x != i]
            rng.shuffle(remaining)
            sub = remaining[0]
            for x in remaining[1:]:
                sub = (sub, x)
            binary_sample.append(tree_matrix((i, sub), n, rng))
        validate(binary_sample)
        for C in subsets(n):
            assert closure(binary_sample, C) == C
            refined_cases += 1
    counts["universal_exact_formula_cases"] = universal_cases
    counts["positive_binary_universal_cases"] = refined_cases

    # Compatible clades can be separately realizable but never jointly realizable.
    example = json.loads((Path(__file__).with_name("example.json")).read_text())
    sample = tuple(matrix(u) for u in example["matrices"])
    C, D = frozenset({0, 1}), frozenset({2, 3})
    assert clade_query(sample, C)["realizable"] and clade_query(sample, D)["realizable"]
    ts = line_parameters(*sample)
    assert all(not (is_clade(tropical(sample, (Q(0), t)), C) and
                    is_clade(tropical(sample, (Q(0), t)), D)) for t in ts)
    counts["simultaneous_obstruction_event_points"] = len(ts)

    report = {"status": "PASS", "arithmetic": "exact rational", "checks": counts,
              "lean": "Source-reviewed draft; not compiled.",
              "scope": "Finite checks support the general proofs and do not establish novelty."}
    print(json.dumps(report, indent=2))
    Path(__file__).with_name("results.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
