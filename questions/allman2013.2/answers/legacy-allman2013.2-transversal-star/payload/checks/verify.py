#!/usr/bin/env python3
"""Independent exact checks: literal pruning, all transversals, scalar obstruction,
zero-factor products, and covariance/MSE domination. Does not invoke Lean.
"""

from fractions import Fraction as F
from functools import lru_cache
import itertools
import json
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from transversal_star import (average_loci, leaves, parse_newick,
                              products_excluding_pairs, transversal_star, upgma)


@lru_cache(None)
def all_trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    first, rest = labels[0], labels[1:]
    answer = []
    for mask in range(1 << len(rest)):
        left = (first,) + tuple(x for i, x in enumerate(rest) if mask >> i & 1)
        right = tuple(x for i, x in enumerate(rest) if not (mask >> i & 1))
        if not right:
            continue
        answer.extend((a, b) for a in all_trees(left) for b in all_trees(right))
    return tuple(answer)


def prune(tree, selected):
    if isinstance(tree, str):
        return tree if tree in selected else None
    left, right = prune(tree[0], selected), prune(tree[1], selected)
    if left is None:
        return right
    if right is None:
        return left
    return (left, right)


def ordinary_depth(tree, a, b):
    if isinstance(tree, str):
        assert a == b == tree
        return 0
    left, right = set(leaves(tree[0])), set(leaves(tree[1]))
    if a in left and b in left:
        return 1 + ordinary_depth(tree[0], a, b)
    if a in right and b in right:
        return 1 + ordinary_depth(tree[1], a, b)
    return 0


def enumerate_transversals(tree, mapping, weights=None):
    species = sorted(set(mapping.values()))
    groups = [[a for a in leaves(tree) if mapping[a] == s] for s in species]
    raw = {a: F(1 if weights is None else weights[a]) for a in leaves(tree)}
    totals = [sum(raw[a] for a in group) for group in groups]
    for choice in itertools.product(*groups):
        probability = F(1)
        for i, a in enumerate(choice):
            probability *= raw[a] / totals[i]
        small = prune(tree, set(choice))
        n = len(species)
        matrix = [[F(0) if i == j else F(2 * (n - ordinary_depth(small, choice[i], choice[j])))
                   for j in range(n)] for i in range(n)]
        yield probability, matrix


def literal_average(tree, mapping, weights=None):
    n = len(set(mapping.values()))
    result = [[F(0) for _ in range(n)] for _ in range(n)]
    mass = F(0)
    for p, matrix in enumerate_transversals(tree, mapping, weights):
        mass += p
        for i in range(n):
            for j in range(n):
                result[i][j] += p * matrix[i][j]
    assert mass == 1
    return result


def profile_mapping(profile):
    mapping = {}
    for i, count in enumerate(profile):
        for a in range(count):
            mapping[f"{i}_{a}"] = str(i)
    return mapping


def check_profiles():
    profiles = [(1, 1, 1), (2, 1, 1), (2, 1, 1, 1), (2, 2, 1), (2, 2, 2), (3, 1, 1, 1)]
    checked = 0
    for profile in profiles:
        mapping = profile_mapping(profile)
        trees = all_trees(tuple(mapping))
        for tree in trees:
            _, matrix = transversal_star(tree, mapping)
            assert matrix == literal_average(tree, mapping), (profile, tree)
            assert all(F(4) <= matrix[i][j] <= 2 * len(profile)
                       for i in range(len(profile)) for j in range(len(profile)) if i != j)
            checked += 1
        print(f"profile {profile}: {len(trees)} gene trees", flush=True)
    return checked


def check_weighted():
    mapping = profile_mapping((2, 2, 1))
    labels = tuple(mapping)
    checked = 0
    for weights in [dict(zip(labels, (1, 3, 2, 7, 1))), dict(zip(labels, (0, 1, 3, 0, 2)))]:
        for tree in all_trees(labels):
            _, matrix = transversal_star(tree, mapping, sample_weights=weights)
            assert matrix == literal_average(tree, mapping, weights)
            checked += 1
    return checked


def check_zero_products():
    checked = 0
    for n in range(2, 7):
        for factors in itertools.product([F(0), F(1, 3), F(1)], repeat=n):
            table = products_excluding_pairs(factors, F(1))
            for i in range(n):
                for j in range(i + 1, n):
                    direct = F(1)
                    for k, x in enumerate(factors):
                        if k not in (i, j):
                            direct *= x
                    assert table[i][j] == direct
            checked += 1
    return checked


def check_witness():
    tree = parse_newick("(((A1,B),A2),(C,D));")
    mapping = {"A1": "A", "A2": "A", "B": "B", "C": "C", "D": "D"}
    species, projected = transversal_star(tree, mapping)
    assert [projected[0][1], projected[2][3], projected[0][2]] == [6, 6, 8]
    raw = []
    for first, second in [("A", "B"), ("C", "D"), ("A", "C")]:
        pairs = list(itertools.product([a for a in mapping if mapping[a] == first],
                                       [a for a in mapping if mapping[a] == second]))
        raw.append(sum(F(2 * (5 - ordinary_depth(tree, a, b))) for a, b in pairs) / len(pairs))
    assert raw == [7, 8, 10]
    # First two affine matching equations force scale zero, contradicting the third.
    assert raw[0] != raw[1] and projected[0][1] == projected[2][3]
    assert projected[0][2] != projected[0][1]
    assert upgma(species, projected) == "(('A','B'),('C','D'));"
    average_names, averaged = average_loci([tree, tree], mapping, [F(1, 3), F(2, 3)])
    assert average_names == species and averaged == projected
    return {"raw_pairs": [str(x) for x in raw], "corrected_pairs": ["6", "6", "8"]}


def check_risks():
    # Arbitrary finite genealogy law, so this checks the model-free variance theorem.
    mapping = profile_mapping((2, 1, 1, 1))
    trees = all_trees(tuple(mapping))
    law = [F(i + 1, len(trees) * (len(trees) + 1) // 2) for i in range(len(trees))]
    assert sum(law) == 1
    pairs = list(itertools.combinations(range(4), 2))
    rng = random.Random(20261129)
    checked = 0
    strict = 0
    for _ in range(40):
        c = [F(rng.randint(-5, 5)) for _ in pairs]
        target = F(rng.randint(-7, 7))
        projected_risk = sampled_risk = residual = F(0)
        for p, tree in zip(law, trees):
            _, matrix = transversal_star(tree, mapping)
            mean = sum(w * matrix[i][j] for w, (i, j) in zip(c, pairs))
            projected_risk += p * (mean - target) ** 2
            for q, small in enumerate_transversals(tree, mapping):
                score = sum(w * small[i][j] for w, (i, j) in zip(c, pairs))
                sampled_risk += p * q * (score - target) ** 2
                residual += p * q * (score - mean) ** 2
        assert sampled_risk == projected_risk + residual
        assert projected_risk <= sampled_risk
        checked += 1
        strict += residual > 0
    return {"contrasts": checked, "strict_improvements": strict}


def main():
    result = {"exhaustive_gene_trees": check_profiles(),
              "nonuniform_weighted_gene_trees": check_weighted(),
              "zero_product_vectors": check_zero_products(),
              "scalar_obstruction": check_witness(),
              "finite_risk_checks": check_risks(),
              "arithmetic": "exact Python fractions; no Lean compilation"}
    print(json.dumps(result, indent=2))
    path = Path(__file__).with_name("results.json")
    path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
