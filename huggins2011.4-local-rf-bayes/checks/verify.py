#!/usr/bin/env python3
"""Independent exhaustive tree-space checks and implementation cross-checks.

Enumeration visits every compatible split set (all unresolved outputs included).
The brute objective does not use the retained-subset formula.
"""
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import solver


def all_trees(n):
    splits = [s for s in range(1 << n) if not s & 1 and 2 <= s.bit_count() <= n - 2]
    out = []
    def visit(tree, options):
        out.append(frozenset(tree))
        for index, split in enumerate(options):
            later = [s for s in options[index + 1:]
                     if not (s & split) or (s & split) == s or (s & split) == split]
            visit(tree + [split], later)
    visit([], splits)
    return out


def literal_risk(candidate, trees, weights, cap):
    # Literal split-by-split disagreement, deliberately independent of solver.distance.
    return sum((weight * min(cap, Q(sum((s in candidate) != (s in tree)
                  for s in set(candidate) | set(tree))))
                for tree, weight in zip(trees, weights)), Q(0))


def verify_case(universe, trees, weights, cap):
    scored = [(literal_risk(t, trees, weights, cap), t) for t in universe]
    best = min(score for score, _ in scored)
    actual = {t for score, t in scored if score == best}
    by_clique = solver.solve_cliques(trees, weights, cap)
    by_radius = solver.solve_radius(trees, weights, cap)
    assert by_clique["risk_raw"] == best
    assert set(by_clique["trees"]) <= actual
    assert by_radius["risk_raw"] == best and set(by_radius["trees"]) == actual
    families = set()
    for cert in by_clique["retained_certificates"]:
        strict, ties = frozenset(cert["strict"]), cert["ties"]
        for bits in range(1 << len(ties)):
            candidate = strict | frozenset(ties[j] for j in range(len(ties)) if bits >> j & 1)
            if solver.feasible(candidate):
                families.add(candidate)
    assert families == actual
    observed = set().union(*trees)
    for tree in actual:
        active = [i for i, t in enumerate(trees) if len(tree ^ t) < cap]
        mass = sum((weights[i] for i in active), Q(0))
        assert mass > 0 and tree <= observed
        assert all(len(trees[i] ^ trees[j]) < 2 * cap for i, j in combinations(active, 2))
        for split in observed:
            support = sum((weights[i] for i in active if split in trees[i]), Q(0))
            assert 2 * support >= mass if split in tree else 2 * support <= mass
    return len(actual)


def main():
    rng = random.Random(201104)
    cases, optimal_trees, paths = 0, 0, 0
    counts = {}
    for n in (4, 5, 6):
        universe = all_trees(n)
        counts[n] = len(universe)
        assert len(universe) == {4: 4, 5: 26, 6: 236}[n]
        for _ in range(10):
            trees = rng.sample(universe, min(5, len(universe)))
            raw = [rng.randrange(1, 7) for _ in trees]
            weights = [Q(x, sum(raw)) for x in raw]
            for cap in (Q(1, 2), Q(1), Q(3, 2), Q(2), Q(5, 2), Q(3), Q(5)):
                optimal_trees += verify_case(universe, trees, weights, cap)
                cases += 1
            path = solver.cap_path(trees, weights)
            previous_mass = Q(0)
            for regime in path:
                lo = Q(regime["cap_raw_left"])
                hi = Q(regime["cap_raw_right"]) if regime["cap_raw_right"] else None
                cap = (lo + hi) / 2 if hi is not None else lo + 1
                true = min(literal_risk(t, trees, weights, cap) for t in universe)
                predicted = Q(regime["intercept_raw"]) + Q(regime["slope"]) * cap
                assert true == predicted
                mass = Q(regime["retained_mass"])
                assert mass >= previous_mass
                previous_mass = mass
                paths += 1
                if lo > 0:
                    assert min(literal_risk(t, trees, weights, lo) for t in universe) == \
                        Q(regime["intercept_raw"]) + Q(regime["slope"]) * lo
    # Complete four-taxon uniform binary example: raw cap 3/2 is the crossover.
    universe = all_trees(4)
    binary = [t for t in universe if len(t) == 1]
    for cap in (Q(1), Q(3, 2), Q(2), Q(10)):
        optimal_trees += verify_case(universe, binary, [Q(1, 3)] * 3, cap)
        cases += 1
    assert len(solver.cap_path(binary, [Q(1, 3)] * 3)) == 2
    print(json.dumps({"status": "passed", "tree_space_sizes": counts,
                      "posterior_cap_cases": cases, "checked_optimal_trees": optimal_trees,
                      "open_cap_regimes": paths,
                      "lean_compilation": "not run"}, indent=2))


if __name__ == "__main__":
    main()
