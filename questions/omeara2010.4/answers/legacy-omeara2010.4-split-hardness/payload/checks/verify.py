#!/usr/bin/env python3
"""Independent literal-tree scores against the implemented reduction and solver."""
from fractions import Fraction as Q
from itertools import combinations, product
import importlib.util
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from split import (coefficients, cut_value, solve, clone_instance, validate,
                   represented_score, solve_represented, padded_clone_instance)
from independent_review import score, fixed_weight_audit, signed_cut_audit
from independent_represented import represented_score as literal_represented
from independent_represented import main as represented_reduction_audit


def run():
    rng = random.Random(416298)
    literal_checks = solver_checks = 0
    for n in (3, 4, 5, 6):
        candidates = [(a, b, c) for a, b in combinations(range(n), 2)
                      for c in range(n) if c not in (a, b)]
        for _ in range(14):
            triples = [rng.choice(candidates) for _ in range(rng.randint(1, 15))]
            labels = sorted({v for t in triples for v in t})
            genes = [tuple(map(str, t)) for t in triples]
            w = rng.choice([Q(0), Q(1, 7), Q(1, 2), Q(9, 10), Q(1)])
            constant, weights = coefficients(genes, w)
            minimum = None
            for bits in product((0, 1), repeat=len(labels)):
                c = dict(zip(labels, bits))
                literal = score([((a, b), d) for a, b, d in triples], c, w)
                predicted = constant + cut_value(weights, {str(k): v for k, v in c.items()})
                assert literal == predicted
                literal_checks += 1
                if len(set(bits)) == 2:
                    minimum = literal if minimum is None else min(minimum, literal)
            result = solve(genes, w)
            assert Q(result["score"]) == minimum
            assert set(result["coloring"].values()) == {0, 1}
            for uv, z in weights.items():
                if z < 0:
                    assert any(v in result["negative_cover"] for v in uv)
            solver_checks += 1
    graph_checks = 0
    possible = list(combinations(range(4), 2))
    for bits in product((0, 1), repeat=6):
        graph = [e for e, b in zip(possible, bits) if b]
        if not graph:
            continue
        data = clone_instance(graph)
        genes, w, p = validate(data)
        result = solve(genes, w, p)
        maxcut = max(sum(c[u] != c[v] for u, v in graph)
                     for c in product((0, 1), repeat=4))
        assert Q(result["score"]) == Q(len(graph)-maxcut, 2*len(graph))
        graph_checks += 1
    print({"literal_score_comparisons": literal_checks,
           "arbitrary_profile_solver_optima": solver_checks,
           "graph_reduction_solver_optima": graph_checks})
    print("Independent root-agent audit:", fixed_weight_audit(), signed_cut_audit())
    represented_comparisons = represented_optima = 0
    for n in (3, 4, 5, 6):
        candidates = [(a, b, c) for a, b in combinations(range(n), 2)
                      for c in range(n) if c not in (a, b)]
        for _ in range(7):
            triples = [rng.choice(candidates) for _ in range(rng.randint(1, 12))]
            labels = sorted({v for t in triples for v in t})
            genes = [tuple(map(str, t)) for t in triples]
            minimum = None
            for bits in product((0, 1), repeat=len(labels)):
                coloring = dict(zip(labels, bits))
                actual = literal_represented([((a, b), c) for a, b, c in triples], coloring)
                predicted = represented_score(genes, {str(v): s for v, s in coloring.items()})
                assert actual == predicted
                if len(set(bits)) == 2:
                    minimum = actual if minimum is None else min(minimum, actual)
                represented_comparisons += 1
            assert Q(solve_represented(genes)["score"]) == minimum
            represented_optima += 1
    gadget = padded_clone_instance([(0, 1), (0, 2), (1, 2)], 2)
    assert len(gadget["genes"]) == 26 and gadget["score_threshold"] == "1/24"
    print({"represented_literal_comparisons": represented_comparisons,
           "represented_reference_optima": represented_optima})
    represented_reduction_audit()


if __name__ == "__main__":
    run()
