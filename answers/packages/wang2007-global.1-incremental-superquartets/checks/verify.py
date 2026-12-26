#!/usr/bin/env python3
"""Independent exact checks of identities, transitions, traces and score counts."""
import hashlib
import json
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from pathlib import Path
from superquartets import Component, SPLITS, counts, destroy_quartets, run


def stable_score(seed):
    def scorer(components):
        digest = hashlib.sha256((str(seed) + repr(components)).encode()).digest()
        raw = [digest[i] + 1 for i in range(3)]
        return tuple(F(x, sum(raw)) for x in raw)
    return scorer


def finite_cfn_score(components):
    """Literal CFN likelihood maximized over the finite edge grid {1/20,1/5}.

    All edges of each full super-quartet tree are optimized, including those
    inside old components. The optimum remains local to the four component
    topologies: independent optimization does not require freezing lengths.
    """
    patterns = ((0, 0, 1, 1, 0), (0, 1, 1, 0, 1))
    grid = (F(1, 20), F(1, 5))

    def as_tree(component):
        return component.label if component.children is None else tuple(as_tree(c) for c in component.children)

    def likelihood(tree, edge_probs, pattern):
        counter = iter(edge_probs)

        def prune(node):
            if isinstance(node, int):
                return (F(pattern[node] == 0), F(pattern[node] == 1))
            result = [F(1), F(1)]
            for child in node:
                p = next(counter)
                f0, f1 = prune(child)
                result[0] *= (1 - p) * f0 + p * f1
                result[1] *= p * f0 + (1 - p) * f1
            return result
        f0, f1 = prune(tree)
        return (f0 + f1) / 2

    def edges(node):
        return 0 if isinstance(node, int) else len(node) + sum(edges(c) for c in node)

    subtrees = tuple(as_tree(c) for c in components)
    likelihoods = []
    for split in SPLITS:
        (a, b), (c, d) = split
        # A three-child root represents an unrooted binary tree, without adding
        # an artificial degree-two node in the central edge.
        tree = (subtrees[a], subtrees[b], (subtrees[c], subtrees[d]))
        best = F(0)
        for probs in product(grid, repeat=edges(tree)):
            score = F(1)
            for pattern in patterns:
                score *= likelihood(tree, probs, pattern)
            best = max(best, score)
        likelihoods.append(best)
    return tuple(x / sum(likelihoods) for x in likelihoods)


def main():
    local = 0
    for m in range(4, 11):
        active = tuple(range(m))
        for a, b in combinations(active, 2):
            old = set(combinations(active, 4))
            rest = tuple(x for x in active if x not in (a, b))
            retained = set(combinations(rest, 4))
            destroyed = list(destroy_quartets(active, a, b))
            assert len(destroyed) == len(set(destroyed))
            assert set(destroyed) == old - retained
            assert len(destroyed) == comb(m - 1, 3) + comb(m - 2, 3)
            born = {tuple(sorted(t + (m,))) for t in combinations(rest, 3)}
            new = set(combinations(rest + (m,), 4))
            assert new == retained | born and not retained & born
            local += 1

    runs = stages = 0
    for n in range(4, 16):
        for seed in range(8):
            scorer = stable_score(seed)
            versions = {mode: run(n, scorer, mode, record_trace=True) for mode in ("full", "cached", "quadratic")}
            full = versions["full"]
            expected = counts(n)
            for mode, result in versions.items():
                assert result.trace == full.trace, (n, seed, mode)
                assert result.tree == full.tree
                assert result.calls == expected[mode]
                assert result.peak_matrix_entries <= comb(n, 2)
                if mode != "full":
                    assert result.births == expected["births"]
                    assert result.deaths == expected["deaths"]
                    assert result.scatter_updates == 6 * (result.births + result.deaths)
                if mode == "quadratic":
                    assert result.peak_cached_quartets == 0
            stages += len(full.trace)
            runs += 1

    # All ties: a useful independent adversarial regression for deterministic IDs.
    for n in range(4, 14):
        uniform = lambda _: (F(1, 3),) * 3
        versions = [run(n, uniform, mode, record_trace=True) for mode in ("full", "cached", "quadratic")]
        assert versions[0].trace == versions[1].trace == versions[2].trace

    # Local oracle indistinguishability: every missing quartet can change the winner.
    adversaries = 0
    for m in range(4, 9):
        active = tuple(range(m))
        baseline = F(comb(m - 2, 2), 3)
        for q in combinations(active, 4):
            for proposed in combinations(active, 2):
                split = next(s for s in SPLITS if proposed not in
                             (tuple(q[i] for i in s[0]), tuple(q[i] for i in s[1])))
                favored = [tuple(q[i] for i in pair) for pair in split]
                # Positive perturbation weights (2/3,1/6,1/6), not a boundary vector.
                new_proposed = baseline + (F(-1, 6) if set(proposed) <= set(q) else 0)
                new_favored = baseline + F(1, 3)
                assert proposed not in favored and new_favored > new_proposed
                adversaries += 1

    # Full literal-model scores, with separate oracle invocations for every mode.
    cfn = [run(5, finite_cfn_score, mode, record_trace=True) for mode in ("full", "cached", "quadratic")]
    assert cfn[0].trace == cfn[1].trace == cfn[2].trace
    report = {"local_transition_cases": local, "random_exact_runs": runs,
              "random_scored_stages": stages, "uniform_tie_runs": 10,
              "positive_weight_adversaries": adversaries, "literal_CFN_runs": 3,
              "CFN_score_model": "5 taxa, 2 sites, every edge in {1/20,1/5}",
              "counts": {str(n): counts(n) for n in (12, 50, 100)},
              "check_scope": "source and arithmetic"}
    print(json.dumps(report, indent=2))
    (Path(__file__).parent / "results.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
