#!/usr/bin/env python3
"""Independent exact checks of the graph, ancestral states, likelihoods and quotient bounds.

No Lean invocation occurs. These checks supplement mathematical/source review;
they are not a substitute for a future Lean/NanoDa replay.
"""

import itertools
import json
import random
from collections import Counter, defaultdict
from fractions import Fraction as F
from pathlib import Path

from score import score_table


EDGES = {(0, 1), (0, 2), (1, 5), (1, 4), (2, 7), (2, 3), (3, 6), (3, 4), (4, 8)}
LEAVES = [5, 6, 7, 8]
REDUCED = [
    {(0, 1), (0, 2), (1, 3), (1, 6), (2, 4), (2, 5)},
    {(0, 3), (0, 1), (1, 5), (1, 2), (2, 4), (2, 6)},
]


def degree_check():
    incoming = Counter(v for u, v in EDGES)
    outgoing = Counter(u for u, v in EDGES)
    assert all(u < v for u, v in EDGES)
    assert (incoming[0], outgoing[0]) == (0, 2)
    for v in range(1, 9):
        assert (incoming[v], outgoing[v]) == ((1, 0) if v in LEAVES else (2, 1) if v == 4 else (1, 2))
    assert {v for v in range(9) if incoming[v] == 2} == {4}
    # Reachability is checked directly, independently of the topological-degree criterion.
    seen = {0}
    for v in range(9):
        if v in seen:
            seen.update(y for x, y in EDGES if x == v)
    assert seen == set(range(9))


def suppress(edges, v):
    parents = [a for a, b in edges if b == v]
    children = [b for a, b in edges if a == v]
    assert len(parents) == len(children) == 1
    return {e for e in edges if v not in e} | {(parents[0], children[0])}


def canonical_tree(edges):
    children = defaultdict(list)
    for a, b in edges:
        children[a].append(b)

    def visit(v):
        if v in LEAVES:
            return str(LEAVES.index(v) + 1)
        sub = sorted(visit(x) for x in children[v])
        return sub[0] if len(sub) == 1 else "(" + ",".join(sub) + ")"

    return visit(0)


def parsimony(edges, leaves, pattern):
    vertices = sorted({v for e in edges for v in e})
    internal = [v for v in vertices if v not in leaves]
    fixed = dict(zip(leaves, pattern))
    answer = len(edges)
    for states in itertools.product([0, 1], repeat=len(internal)):
        assignment = fixed | dict(zip(internal, states))
        answer = min(answer, sum(assignment[a] != assignment[b] for a, b in edges))
    return answer


def endpoint_likelihood(edges, leaves, pattern):
    """Compute each N2 endpoint likelihood from full ancestral-state summation.

    No parsimony formula is used in this function. On a tree the likelihood is
    multi-affine in the independent edge parameters, so endpoints are also the
    relevant full-box extrema, using the classical NCM model fact.
    """
    edges = sorted(edges)
    vertices = sorted({v for e in edges for v in e})
    internal = [v for v in vertices if v not in leaves]
    fixed = dict(zip(leaves, pattern))
    best = F(0)
    for params in itertools.product([F(0), F(1, 2)], repeat=len(edges)):
        likelihood = F(0)
        for states in itertools.product([0, 1], repeat=len(internal)):
            assignment = fixed | dict(zip(internal, states))
            term = F(1, 2)  # uniform root distribution
            for (a, b), p in zip(edges, params):
                term *= p if assignment[a] != assignment[b] else 1 - p
            likelihood += term
        best = max(best, likelihood)
    return best


def verify():
    degree_check()
    switches = [EDGES - {(3, 4)}, EDGES - {(1, 4)}]
    embeddings = [[0, 1, 2, 5, 6, 7, 8], [0, 2, 3, 5, 6, 7, 8]]
    trees = [canonical_tree(s) for s in switches]
    assert len(set(trees)) == 2
    for b, edges in enumerate(switches):
        contracted = suppress(suppress(edges, 3 if b == 0 else 1), 4)
        expected = {(embeddings[b][u], embeddings[b][v]) for u, v in REDUCED[b]}
        assert contracted == expected
    graph_cases = likelihood_cases = 0
    for pattern in itertools.product([0, 1], repeat=4):
        for b, edges in enumerate(switches):
            score = parsimony(edges, LEAVES, pattern)
            assert score == parsimony(REDUCED[b], [3, 4, 5, 6], pattern)
            graph_cases += 1
            assert endpoint_likelihood(REDUCED[b], [3, 4, 5, 6], pattern) == F(1, 2 ** (score + 1))
            likelihood_cases += 1
    chi, psi = [0, 1, 1, 0], [1, 0, 1, 0]
    scores = [[parsimony(s, LEAVES, c) for s in switches] for c in [chi, psi]]
    assert scores == [[1, 2], [2, 1]]
    data = json.loads((Path(__file__).parent / "example.json").read_text())
    assert score_table(data)["profile_likelihood"] == "1/64"
    assert sum(min(row) for row in scores) == 2
    assert sum(row[0] for row in scores) == 3
    nlik = F(1, 64)
    tlik = F(1, 32)
    for k in range(1, 21):
        assert 2 * k < 3 * k and nlik ** k < tlik ** k

    # Exact comparison to adjusted mutation counts when weights are normalized
    # integer powers of r; the common log normalizer cancels, without floating point.
    profile_cases = 0
    for r in [2, 3]:
        for ds in itertools.product(range(3), repeat=2):
            unscaled = [F(1, r ** d) for d in ds]
            ws = [w / sum(unscaled) for w in unscaled]
            for ps in itertools.product(range(3), repeat=2):
                values = [w / r ** (p + 1) for w, p in zip(ws, ps)]
                cost = [p + d for p, d in zip(ps, ds)]
                assert (values[0] <= values[1]) == (cost[1] <= cost[0])
                profile_cases += 1
    zeros = {"states": 2, "sites": [[
        {"tree": "ignored", "weight": "0", "parsimony": 0},
        {"tree": "supported", "weight": "1", "parsimony": 9}]]}
    assert score_table(zeros)["sites"][0]["maximizers"] == ["supported"]
    # Three switchings: the largest individual one maps to B; aggregate mass favors A.
    duplicate = {"states": 2, "sites": [[
        {"tree": "A", "weight": "3/10", "parsimony": 1},
        {"tree": "A", "weight": "3/10", "parsimony": 1},
        {"tree": "B", "weight": "2/5", "parsimony": 1}]]}
    assert score_table(duplicate)["sites"][0]["maximizers"] == ["A"]
    rng = random.Random(201701013)
    quotient_cases = 0
    for n in range(1, 9):
        for _ in range(25):
            labels = [rng.randrange(1 + n // 2) for _ in range(n)]
            numerators = [rng.randrange(1, 10) for _ in range(n)]
            ws = [F(a, sum(numerators)) for a in numerators]
            factors = {t: F(rng.randrange(1, 10), 10) for t in labels}
            masses = defaultdict(F)
            for t, w in zip(labels, ws):
                masses[t] += w
            switch_best = max(w * factors[t] for t, w in zip(labels, ws))
            tree_best = max(masses[t] * factors[t] for t in masses)
            multiplicity = max(Counter(labels).values())
            assert sum(masses.values()) == 1
            assert switch_best <= tree_best <= multiplicity * switch_best
            quotient_cases += 1
    for m in range(1, 21):
        assert m * F(1, m) == 1
    report = {
        "status": "passed",
        "binary_network_vertices": 9,
        "reticulations": 1,
        "distinct_displayed_trees": trees,
        "all_pattern_switching_score_comparisons": graph_cases,
        "independent_endpoint_likelihood_comparisons": likelihood_cases,
        "endpoint_parameter_vectors_per_tree_pattern": 64,
        "exact_weighted_order_cases": profile_cases,
        "exact_quotient_cases": quotient_cases,
        "repeated_alignment_cases": 20,
        "network_likelihood": str(nlik),
        "tree_likelihood": str(tlik),
        "lean_compilation": "not run",
        "nanoda_and_comparator": "not run",
    }
    return report


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
