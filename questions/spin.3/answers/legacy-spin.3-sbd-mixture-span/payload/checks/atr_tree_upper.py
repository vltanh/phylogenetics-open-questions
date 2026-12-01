#!/usr/bin/env python3
"""Independent exact latent-state checks for the ATR arbitrary-tree upper bound."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path

checks = Counter()
states = range(3)
pi = (F(1, 2), F(1, 3), F(1, 6))
f = ((F(1), F(-3, 2), F(0)), (F(1), F(1), F(-5)))
identity = [[F(a == b) for b in states] for a in states]


def check(ok, name):
    assert ok, name
    checks[name] += 1


def multiply(a, b):
    return [[sum((a[i][k] * b[k][j] for k in states), F(0)) for j in states] for i in states]


def matrix_product(matrices):
    result = identity
    for matrix in matrices:
        result = multiply(result, matrix)
    return result


def build(shape):
    vertices, edges, leaves, paths = [], [], [], []

    def visit(t, path):
        node = len(vertices)
        vertices.append(node)
        if t is None:
            leaves.append(node)
            paths.append(tuple(path))
            return node
        for child in t:
            edge = len(edges)
            edges.append(None)
            child_node = visit(child, path + [edge])
            edges[edge] = (node, child_node)
        return node

    visit(shape, [])
    return vertices, edges, leaves, paths


def latent_law(vertices, edges, leaves, kernels, root):
    result = defaultdict(F)
    for assignment in product(states, repeat=len(vertices)):
        weight = root[assignment[0]]
        for e, (a, b) in enumerate(edges):
            weight *= kernels[e][assignment[a]][assignment[b]]
        result[tuple(assignment[i] for i in leaves)] += weight
    return dict(result)


def pruning_law(shape, kernels, pi, pattern):
    edge_counter = 0
    leaf_counter = 0

    def message(t):
        nonlocal edge_counter, leaf_counter
        if t is None:
            observed = pattern[leaf_counter]
            leaf_counter += 1
            return [F(a == observed) for a in states]
        terms = []
        for child in t:
            edge = edge_counter
            edge_counter += 1
            child_message = message(child)
            terms.append([sum((kernels[edge][a][b] * child_message[b] for b in states), F(0))
                          for a in states])
        return [terms[0][a] * terms[1][a] for a in states]

    msg = message(shape)
    return sum((pi[a] * msg[a] for a in states), F(0))


shapes = [None, (None, None), ((None, None), None), (None, (None, None)),
          ((None, None), (None, None)), (None, (None, (None, None)))]
latent_assignments = 0
for shape in shapes:
    vertices, edges, leaves, paths = build(shape)
    kernels = []
    for edge in range(len(edges)):
        coefficients = (F(1, 100 + edge), F(1, 150 + 2 * edge))
        kernel = [[pi[b] * (1 + sum((coefficients[j] * f[j][a] * f[j][b] for j in range(2)), F(0)))
                   for b in states] for a in states]
        kernels.append(kernel)
        for a in states:
            check(sum(kernel[a]) == 1, "edge_stochastic")
            for b in states:
                check(kernel[a][b] > 0, "edge_positive")
                check(pi[a] * kernel[a][b] == pi[b] * kernel[b][a], "edge_reversible")
        for b in states:
            check(sum(pi[a] * kernel[a][b] for a in states) == pi[b], "edge_stationary")
    for a in kernels:
        for b in kernels:
            check(multiply(a, b) == multiply(b, a), "edge_commutation")
    law = latent_law(vertices, edges, leaves, kernels, pi)
    latent_assignments += 3 ** len(vertices)
    check(sum(law.values()) == 1, "actual_tree_mass")
    for x, value in law.items():
        check(value == pruning_law(shape, kernels, pi, x), "actual_pruning_identity")
    for i in range(len(leaves)):
        path_kernel = matrix_product(kernels[e] for e in paths[i])
        for a in states:
            actual = sum(value for x, value in law.items() if x[i] == a)
            check(actual == pi[a], "actual_leaf_marginal")
            check(actual == sum(pi[b] * path_kernel[b][a] for b in states), "root_leaf_path_formula")
    for i in range(len(leaves)):
        for j in range(len(leaves)):
            prefix = 0
            while prefix < min(len(paths[i]), len(paths[j])) and paths[i][prefix] == paths[j][prefix]:
                prefix += 1
            leaf_path = list(reversed(paths[i][prefix:])) + list(paths[j][prefix:])
            path_kernel = matrix_product(kernels[e] for e in leaf_path)
            for a in states:
                for b in states:
                    actual = sum(value for x, value in law.items() if x[i] == a and x[j] == b)
                    reverse = sum(value for x, value in law.items() if x[i] == b and x[j] == a)
                    check(actual == reverse, "actual_pair_symmetry")
                    check(actual == pi[a] * path_kernel[a][b], "leaf_path_joint_formula")
    signed_root = (F(2), F(-1), F(3))
    signed_law = latent_law(vertices, edges, leaves, kernels, signed_root)
    check(sum(signed_law.values()) == sum(signed_root), "arbitrary_root_mass")
    for i, path in enumerate(paths):
        path_kernel = matrix_product(kernels[e] for e in path)
        for a in states:
            actual = sum(value for x, value in signed_law.items() if x[i] == a)
            expected = sum(signed_root[b] * path_kernel[b][a] for b in states)
            check(actual == expected, "arbitrary_root_leaf_marginal")

# Strictly positive, individually reversible kernels can fail pair symmetry
# if global commutation is removed. This checks that the hypothesis matters.
uniform = (F(1, 3),) * 3
swap01, swap12 = (1, 0, 2), (0, 2, 1)
def mixed_permutation(perm):
    return [[F(1, 6) + F(perm[a] == b, 2) for b in states] for a in states]
A, B = mixed_permutation(swap01), mixed_permutation(swap12)
check(multiply(A, B) != multiply(B, A), "noncommuting_control")
vertices, edges, leaves, _ = build((None, None))
counterexample = latent_law(vertices, edges, leaves, [A, B], uniform)
check(any(counterexample[a, b] != counterexample[b, a] for a in states for b in states),
      "noncommuting_pair_asymmetry")

result = {"status": "passed", "total_assertions": sum(checks.values()),
          "categories": dict(checks), "shapes": len(shapes),
          "latent_assignments_per_root_family": latent_assignments,
          "arithmetic": "exact rational", "lean_compilation": False}
Path(__file__).with_name("atr-tree-upper-results.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
