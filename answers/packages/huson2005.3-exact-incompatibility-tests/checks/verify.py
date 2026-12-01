#!/usr/bin/env python3
"""Independent exact tests. They supplement, and do not replace, the general proof."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, prod
import json
from pathlib import Path
import random
from calibrate import calibrate_circle, verify_certificate, diagonals, cross


def subsets(items):
    items = tuple(items)
    for bits in range(1 << len(items)):
        yield frozenset(items[i] for i in range(len(items)) if bits >> i & 1)


def compatible(S, edges):
    return all(not ({i, j} <= S) for i, j in edges)


def rejection(A, edges):
    return not compatible(A, edges)


def maximal_sets(vertices, edges):
    return [S for S in subsets(vertices) if compatible(S, edges) and
            all(not compatible(S | {v}, edges) for v in set(vertices) - S)]


def graph_checks():
    structures = laws = 0
    for m in range(1, 6):
        V = range(m)
        all_edges = tuple(combinations(V, 2))
        # Every graph through four vertices; a deterministic sample at five vertices.
        masks = range(1 << len(all_edges)) if m <= 4 else range(0, 1 << len(all_edges), 13)
        for mask in masks:
            E = {e for k, e in enumerate(all_edges) if mask >> k & 1}
            maximal = maximal_sets(V, E)
            for S in maximal:
                for B in subsets(V):
                    assert rejection(S | B, E) == bool(B - S)
                    structures += 1
            # Independent Bernoulli exceedances with heterogeneous exact probabilities.
            p = [F(i + 1, 2 * m + 3) for i in V]
            pmf = {B: prod((p[i] if i in B else 1 - p[i] for i in V), start=F(1))
                   for B in subsets(V)}
            exact = max(sum((mass for B, mass in pmf.items() if rejection(B | S, E)), F(0))
                        for S in subsets(V) if compatible(S, E))
            envelope = max(1 - prod((1 - p[i] for i in set(V) - S), start=F(1))
                           for S in maximal)
            assert exact == envelope
            # A dependent noise law, assigning unequal mass to all activation sets.
            pmf2 = {B: F(1 + sum(1 << i for i in B)) for B in subsets(V)}
            normalizer = sum(pmf2.values(), F(0))
            pmf2 = {B: mass / normalizer for B, mass in pmf2.items()}
            exact2 = max(sum((mass for B, mass in pmf2.items() if rejection(B | S, E)), F(0))
                         for S in subsets(V) if compatible(S, E))
            envelope2 = max(sum((mass for B, mass in pmf2.items() if B - S), F(0))
                            for S in maximal)
            assert exact2 == envelope2
            laws += 2
    return structures, laws


@lru_cache(None)
def triangulations(i, j):
    if j == i + 1:
        return (frozenset(),)
    return tuple(frozenset({(i, j)}) | L | R
                 for k in range(i + 1, j)
                 for L in triangulations(i, k)
                 for R in triangulations(k, j))


def circle_checks():
    rng = random.Random(20053)
    structures = calibrations = 0
    for n in range(3, 10):
        D = diagonals(n)
        trees = [T & set(D) for T in triangulations(0, n - 1)]
        assert len(trees) == comb(2 * (n - 2), n - 2) // (n - 1)
        for T in trees:
            assert len(T) == n - 3
            assert all(not cross(a, b) for a in T for b in T)
            assert all(any(cross(a, b) for a in T) for b in set(D) - T)
            structures += 1
        if n <= 7:
            brute = set(maximal_sets(D, {tuple((a, b)) for a, b in combinations(D, 2) if cross(a, b)}))
            assert set(trees) == brute
        for rep in range(20):
            q = {e: F(rng.randrange(1, 20), 20) for e in D}
            result = calibrate_circle(n, q)
            assert verify_certificate(n, q, result)
            expected = min(prod((q[e] for e in D if e not in T), start=F(1)) for T in trees)
            assert result["outside_cdf"] == expected
            assert result["transitions"] == comb(n, 3)
            calibrations += 1
        q = {e: F(19, 20) for e in D}
        result = calibrate_circle(n, q)
        assert result["size"] == 1 - F(19, 20) ** ((n - 2) * (n - 3) // 2)
    return structures, calibrations


def path_counterexample():
    V = range(3)
    E = {(0, 1), (1, 2)}
    sets = maximal_sets(V, E)
    assert set(sets) == {frozenset({1}), frozenset({0, 2})}
    q = F(19, 20)
    correct = max(1 - q ** (3 - len(S)) for S in sets)
    incorrect_maximum_size = 1 - q
    assert correct == F(39, 400) > incorrect_maximum_size


if __name__ == "__main__":
    a, b = graph_checks()
    c, d = circle_checks()
    path_counterexample()
    report = {"structural_graph_checks": a, "exact_graph_laws": b,
              "triangulations_checked": c, "heterogeneous_circle_calibrations": d,
              "largest_circle_taxon_count": 9,
              "kernel_evidence": "checks/build-repair-verification.json (separate executed audit)", "status": "all exact Python checks passed"}
    print(json.dumps(report, indent=2))
    (Path(__file__).parent / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
