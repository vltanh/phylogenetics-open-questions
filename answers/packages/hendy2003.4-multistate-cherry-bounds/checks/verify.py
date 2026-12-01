#!/usr/bin/env python3
"""Independent exact checks; this does not compile or kernel-check Lean."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations
import json
from pathlib import Path

from cherry_bound import (calculate_bound, cell_correction, cherries, leaves, jc_pair,
                          likelihood, normalize, parse_document, pooled_pair, split_counts)


def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for rest in compositions(n - i, k - 1):
                yield (i,) + rest


def convolution(a, b):
    return [sum(a[x] * b[x ^ d] for x in range(len(a))) for d in range(len(a))]


def kernel_power(k, n):
    out = [F(1)] + [F(0)] * (len(k) - 1)
    while n:
        if n & 1:
            out = convolution(out, k)
        k = convolution(k, k)
        n >>= 1
    return out


def jc(theta, q=4):
    return [(1 + (q - 1) * theta) / q] + [(1 - theta) / q] * (q - 1)


def kimura_flips(a, b, c):
    return convolution(convolution([1-a, a, F(0), F(0)],
                                   [1-b, F(0), b, F(0)]),
                       [1-c, F(0), F(0), c])


def rooted_distribution(tree, edge_kernel, path=()):
    """Root state is zero; direct conditional-distribution pruning."""
    if isinstance(tree, int):
        return (tree,), {(0,): F(1)}
    child_results = []
    for side, child in enumerate(tree):
        labels, dist = rooted_distribution(child, edge_kernel, path + (side,))
        kernel = edge_kernel[path + (side,)]
        shifted = Counter()
        for pattern, p in dist.items():
            for g, pg in enumerate(kernel):
                shifted[tuple(x ^ g for x in pattern)] += p * pg
        child_results.append((labels, shifted))
    (la, da), (lb, db) = child_results
    joined = {a+b: pa*pb for a, pa in da.items() for b, pb in db.items()}
    assert sum(joined.values()) == 1
    return la + lb, joined


def canonical_tree_distribution(tree, edge_kernel, order):
    labels, raw = rooted_distribution(tree, edge_kernel)
    pos = [labels.index(x) for x in order]
    out = Counter()
    for pattern, p in raw.items():
        out[normalize(tuple(pattern[i] for i in pos))] += p
    assert sum(out.values()) == 1
    return out


def clock_edges(tree, heights, kernel_at_duration):
    out = {}
    def visit(node, path):
        if isinstance(node, int):
            return
        for side, child in enumerate(node):
            child_path = path + (side,)
            hchild = 0 if isinstance(child, int) else heights[child_path]
            duration = heights[path] - hchild
            assert duration >= 0
            out[child_path] = kernel_at_duration(duration)
            visit(child, child_path)
    visit(tree, ())
    return out


def jc_fidelity_edges(tree, fidelities):
    out = {}
    def visit(node, path):
        if isinstance(node, int):
            return
        for side, child in enumerate(node):
            child_path = path + (side,)
            fchild = F(1) if isinstance(child, int) else fidelities[child_path]
            out[child_path] = jc(fidelities[path] / fchild)
            visit(child, child_path)
    visit(tree, ())
    return out


def check_generative():
    laws = 0
    for q in (2, 4, 8):
        kernels = [[F(1, q)] * q, [F(1)] + [F(0)] * (q-1),
                   [F(i+1, q*(q+1)//2) for i in range(q)]]
        weights = [F(1, 10), F(2, 10), F(3, 10), F(4, 10)]
        parent = [0, 1, q-1, q//2]
        observation = [0, 1, 0, 2]
        for K in kernels:
            pair = convolution(K, K)
            outside = [sum(weights[i] for i in range(4) if observation[i] == r)
                       for r in range(3)]
            direct = Counter()
            for omega, u, v in product(range(4), range(q), range(q)):
                direct[u ^ v, observation[omega], parent[omega] ^ u] += (
                    weights[omega] * K[u] * K[v])
            assert sum(direct.values()) == 1
            for d, r, g in product(range(q), range(3), range(q)):
                pruning = sum(weights[i] * K[g ^ parent[i]] * K[g ^ parent[i] ^ d]
                              for i in range(4) if observation[i] == r)
                assert pruning == direct[d, r, g] == direct[d, r, g ^ d]
            for d, r in product(range(q), range(3)):
                assert sum(direct[d, r, g] for g in range(q)) == pair[d] * outside[r]
            assert all(pair[0] >= x for x in pair)
            laws += 1
    return laws


def check_orbits_and_pools():
    grid = [tuple(F(x, 8) for x in c) for c in compositions(8, 4)]
    count_vectors = list(product(range(3), repeat=4))
    orbit_checks = pool_checks = 0
    for counts in count_vectors:
        for d in range(4):
            bound = cell_correction(counts, d)
            if sum(counts):
                fit = [F(counts[g] + counts[g ^ d], 2*sum(counts)) for g in range(4)]
                assert sum(fit) == 1
                assert likelihood(counts, fit) == bound
                assert all(fit[g] == fit[g ^ d] for g in range(4))
            for p in grid:
                if all(p[g] == p[g ^ d] for g in range(4)):
                    assert likelihood(counts, p) <= bound
            orbit_checks += 1
        bound, fitted, pool = pooled_pair(counts)
        if sum(counts):
            averages = [F(sum(counts[i] for i in (0,)+s), 1+len(s))
                        for m in range(4) for s in combinations(range(1, 4), m)]
            assert F(sum(counts[i] for i in pool), len(pool)) == max(averages)
        for p in grid:
            if all(x <= p[0] for x in p):
                assert likelihood(counts, p) <= bound
        pool_checks += 1
    return orbit_checks, pool_checks


def check_cfn_identity():
    checks = 0
    for a, b in product(range(5), repeat=2):
        total = a+b
        B = F(1) if not total else F(2*a, total)**a * F(2*b, total)**b
        assert cell_correction([a, b], 0) == F(1, 2)**total * B
        assert cell_correction([a, b], 1) == F(1, 2)**total
        checks += 1
    return checks


def check_jc_pairs():
    checks = 0
    for counts in product(range(3), repeat=4):
        bound, fit, _ = jc_pair(counts)
        assert F(1, 4) <= fit[0] <= 1 and fit[1] == fit[2] == fit[3]
        assert likelihood(counts, fit) == bound <= pooled_pair(counts)[0]
        for denominator in (4, 7, 10):
            for i in range(denominator+1):
                kernel = jc(F(i, denominator))
                pair = convolution(kernel, kernel)
                assert pair == jc(F(i, denominator)**2)
                assert likelihood(counts, pair) <= bound
        checks += 1
    return checks


def check_tree_bounds():
    tree = ((0, 1), (2, (3, 4)))
    order = tuple(range(5))
    heights = {(): 4, (0,): 1, (1,): 3, (1, 1): 1}
    bases = ([F(3, 4), F(1, 4)], jc(F(1, 2)),
             kimura_flips(F(1, 8), F(1, 5), F(1, 5)),
             kimura_flips(F(1, 8), F(1, 5), F(1, 6)))
    checks = 0
    for model_index, base in enumerate(bases):
        q = len(base)
        edges = clock_edges(tree, heights, lambda n: kernel_power(base, n))
        distribution = canonical_tree_distribution(tree, edges, order)
        histograms = [Counter({pattern: 1+(i % 3) for i, pattern in enumerate(sorted(distribution))}),
                      Counter({pattern: 2 for i, pattern in enumerate(sorted(distribution)) if i % 5 == 0}),
                      Counter({(0, 0, 0, 0, 0): 4})]
        for hist in histograms:
            observed = F(1)
            for pattern, n in hist.items():
                observed *= distribution[pattern] ** n
            fixed, _, _ = calculate_bound(tree, hist, order, q.bit_length()-1, False)
            best, trace, _ = calculate_bound(tree, hist, order, q.bit_length()-1, True)
            assert 0 < observed <= best <= fixed <= 1
            if model_index == 1:
                jc_bound, _, _ = calculate_bound(tree, hist, order, 2, True, "jc")
                assert observed <= jc_bound <= best
            # Check the original one-step inequality against actual marginal laws,
            # without replacing either marginal by a statistical estimate.
            for pair in cherries(tree):
                eta, pn, rn, rest, _ = split_counts(hist, order, pair, q)
                pd = [F(0)] * q
                rd = Counter()
                for pattern, prob in distribution.items():
                    pd[pattern[pair[0]] ^ pattern[pair[1]]] += prob
                    r = normalize(tuple(pattern[i] for i in rest))
                    rd[r] += prob
                marginal = likelihood(pn, pd)
                for r, n in rn.items():
                    marginal *= rd[r] ** n
                assert observed <= eta * marginal
            checks += 1
    return checks


def check_unequal_arms():
    K, L, outside = jc(F(3, 5)), jc(F(1, 5)), jc(F(9, 10))
    row = [sum(outside[y]*K[g ^ y]*L[g ^ y ^ 1] for y in range(4))
           for g in range(4)]
    bound = sum(row) * cell_correction([1, 0, 0, 0], 1)
    assert row[0] > bound and row[0] != row[1]
    return {"actual": str(row[0]), "invalid_equal_arm_bound": str(bound)}


def write_example():
    true_tree = ((0, 1), (2, (3, 4)))
    wrong_tree = ((0, 2), (1, (3, 4)))
    hist = Counter({(0, 0, j, k, k): 1 for j, k in product(range(4), repeat=2)})
    edges = jc_fidelity_edges(true_tree,
        {(): F(1, 10), (0,): F(9, 10), (1,): F(1, 5), (1, 1): F(9, 10)})
    dist = canonical_tree_distribution(true_tree, edges, tuple(range(5)))
    incumbent = F(1)
    for pattern, count in hist.items():
        incumbent *= dist[pattern] ** count
    bound, steps, states = calculate_bound(wrong_tree, hist, tuple(range(5)), 2, True)
    assert bound < incumbent
    doc = {"alphabet_bits": 2, "tree": wrong_tree, "leaf_order": list(range(5)),
           "patterns": [{"states": list(p), "count": n} for p, n in sorted(hist.items())]}
    out = Path(__file__).resolve().parent / "example.json"
    out.write_text(json.dumps(doc, indent=2) + "\n")
    evidence = {"generating_incumbent_tree": true_tree,
                "vertex_fidelities": {"root": "1/10", "0,1": "9/10",
                                      "2,3,4": "1/5", "3,4": "9/10"},
                "incumbent_relative_likelihood": str(incumbent),
                "wrong_tree_upper_bound": str(bound),
                "incumbent_over_upper_bound": str(incumbent / bound),
                "discard_wrong_tree": bound < incumbent,
                "sites": sum(hist.values()), "exact_arithmetic": True}
    (out.parent / "example_result.json").write_text(json.dumps(evidence, indent=2) + "\n")
    return evidence


def main():
    try:
        parse_document({"alphabet_bits": True})
    except ValueError as error:
        assert "alphabet_bits" in str(error)
    else:
        raise AssertionError("Boolean alphabet_bits must be rejected.")
    laws = check_generative()
    orbit_checks, pool_checks = check_orbits_and_pools()
    binary = check_cfn_identity()
    jc_cases = check_jc_pairs()
    trees = check_tree_bounds()
    counterexample = check_unequal_arms()
    example = write_example()
    print(json.dumps({"status": "passed", "explicit_latent_laws": laws,
                     "symmetric_cell_cases": orbit_checks, "pooled_count_vectors": pool_checks,
                     "exact_CFN_recoveries": binary, "five_leaf_tree_likelihood_checks": trees,
                     "exact_JC_pair_cases": jc_cases,
                     "unequal_arm_counterexample": counterexample,
                     "pruned_example": example["discard_wrong_tree"],
                     "Lean_execution": "not invoked by this checker; recorded in docs/verification.md"}, indent=2))


if __name__ == "__main__":
    main()
