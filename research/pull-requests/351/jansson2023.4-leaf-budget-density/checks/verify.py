#!/usr/bin/env python3
"""Independent literal-tree and exact-arithmetic checks for the reductions."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import random
from solver import build, leaves, prune, score, mass, solve


@lru_cache(None)
def trees(taxa):
    if len(taxa) == 1:
        return (taxa[0],)
    result = []
    # All unordered binary rooted trees, not generated from source hierarchies.
    for j in range(1, len(taxa)):
        for rest in combinations(taxa[1:], j - 1):
            A = (taxa[0],) + rest
            B = tuple(x for x in taxa if x not in A)
            for L in trees(A):
                for R in trees(B):
                    result.append((L, R))
    return tuple(result)


def literal_display(tree, a, b, c):
    def paths(t, path=()):
        if isinstance(t, int):
            return {t: path}
        return {x: p for j, child in enumerate(t) for x, p in paths(child, path + (j,)).items()}
    P = paths(tree)
    if not {a, b, c} <= P.keys():
        return False
    def common(x, y):
        return next((j for j, (u, v) in enumerate(zip(x, y)) if u != v), min(len(x), len(y)))
    return common(P[a], P[b]) > common(P[a], P[c]) == common(P[b], P[c])


def literal_score(tree, triplets):
    return sum((w for a, b, c, w in triplets if literal_display(tree, a, b, c)), Fraction(0))


def main():
    counts = {'hypergraph_instances': 0, 'subset_optima': 0,
              'graph_budget_cases': 0, 'weighted_instances': 0,
              'restriction_comparisons': 0, 'binary_trees': 0}
    # All unweighted hypergraphs on at most four taxa, canonical orientation.
    for n in range(1, 5):
        X = tuple(range(n))
        triples = list(combinations(X, 3))
        for mask in range(1 << len(triples)):
            R = [(b, c, a, Fraction(1)) for i, (a, b, c) in enumerate(triples) if mask >> i & 1]
            counts['hypergraph_instances'] += 1
            W = build(X, R)
            assert literal_score(W, R) == len(R)
            for k in range(1, n + 1):
                for S in combinations(X, k):
                    target = mass(S, R)
                    candidates = trees(S)
                    assert max(literal_score(T, R) for T in candidates) == target
                    assert literal_score(prune(W, S), R) == target
                    counts['subset_optima'] += 1
    # Every graph through five vertices; every feasible budget. The witness is
    # a height-two root with outgroup 0, independent of the BUILD constructor.
    for n in range(2, 6):
        X = tuple(range(n))
        pairs = list(combinations(X, 2))
        for mask in range(1 << len(pairs)):
            E = [p for i, p in enumerate(pairs) if mask >> i & 1]
            R = [(a + 1, b + 1, 0, Fraction(1)) for a, b in E]
            W = (0, tuple(x + 1 for x in X))
            assert literal_score(W, R) == len(E)
            for k in range(1, n + 1):
                graph_opt = max(sum(a in S and b in S for a, b in E) for S in combinations(X, k))
                tree_opt = max(literal_score(prune(W, S), R)
                               for S in combinations((0,) + tuple(x + 1 for x in X), k + 1))
                assert tree_opt == graph_opt
                # No omitted-outgroup solution can have positive score.
                assert all(literal_score(prune(W, S), R) == 0
                           for S in combinations(tuple(x + 1 for x in X), min(k + 1, n)))
                counts['graph_budget_cases'] += 1
    rng = random.Random(20261129)
    for iteration in range(150):
        n = rng.randrange(3, 7)
        X = tuple(range(n))
        witness = rng.choice(trees(X))
        R = []
        for abc in combinations(X, 3):
            for c in abc:
                a, b = (x for x in abc if x != c)
                if literal_display(witness, a, b, c) and rng.randrange(3):
                    R.append((a, b, c, Fraction(rng.randrange(10), rng.randrange(1, 8))))
        k = rng.randrange(1, n + 1)
        data = {'taxa': list(X), 'leaves': k,
                'triplets': [[a, b, c, str(w)] for a, b, c, w in R]}
        result = solve(data)
        expected = max(mass(S, R) for S in combinations(X, k))
        assert Fraction(result['score']) == expected
        for S in combinations(X, k):
            restricted = prune(witness, S)
            assert literal_score(restricted, R) == score(restricted, R) == mass(S, R)
            counts['restriction_comparisons'] += 1
        counts['weighted_instances'] += 1
    for n in range(1, 7):
        assert len(trees(tuple(range(n)))) == [1, 1, 3, 15, 105, 945][n - 1]
        counts['binary_trees'] += len(trees(tuple(range(n))))
    # An inconsistent input is outside the solver's stated domain.
    try:
        solve({'taxa': [0, 1, 2], 'leaves': 3, 'triplets': [[0, 1, 2], [0, 2, 1]]})
    except ValueError:
        pass
    else:
        raise AssertionError('incompatibility was not rejected')
    report = {'status': 'passed', 'checks': counts,
              'scope': 'finite error-detection checks, not a proof or Lean kernel verification'}
    Path(__file__).with_name('verification.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
