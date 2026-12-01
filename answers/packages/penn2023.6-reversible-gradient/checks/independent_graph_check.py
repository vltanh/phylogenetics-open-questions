#!/usr/bin/env python3
"""Independent raw-graph expectation and tangent-derivative audit."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import importlib.util, json, sys

BASE = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('reverse', BASE / 'checks/reversible_gradme.py')
module = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = module
spec.loader.exec_module(module)

def graph_score(choices, costs, rooted):
    graph = {0: {-1}, 1: {-1}, -1: {0, 1}} if rooted else {0: {1}, 1: {0}}
    for k, sister in enumerate(choices, 2):
        parent, = graph[sister]
        node = -k
        graph[parent].remove(sister)
        graph[parent].add(node)
        graph[sister] = {node}
        graph[node] = {parent, sister, k}
        graph[k] = {node}
    total = F(0)
    for i in range(len(costs)):
        distance = {i: 0}
        todo = [i]
        for x in todo:
            for y in graph[x]:
                if y not in distance:
                    distance[y] = distance[x] + 1
                    todo.append(y)
        for j in range(i + 1, len(costs)):
            total += (costs[i][j] + costs[j][i]) * F(1, 2 ** distance[j])
    return total

def independent(rows, costs, rooted):
    result = F(0)
    gradient = [[F(0) for _ in row] for row in rows]
    count = 0
    for choices in product(*(range(len(row)) for row in rows)):
        score = graph_score(choices, costs, rooted)
        weights = [rows[t][j] for t, j in enumerate(choices)]
        prefix = [F(1)]
        for w in weights:
            prefix.append(prefix[-1] * w)
        suffix = F(1)
        result += score * prefix[-1]
        for t in reversed(range(len(rows))):
            gradient[t][choices[t]] += score * prefix[t] * suffix
            suffix *= weights[t]
        count += 1
    return result, gradient, count

cases = trees = entries = 0
for n in range(2, 9):
    costs = [[F((7*i + 3*j + 1) % 13 - 4, 3) for j in range(n)] for i in range(n)]
    for mode in ('uniform', 'vertex', 'zero_mixed'):
        rows = []
        for k in range(2, n):
            if mode == 'uniform':
                raw = [1] * k
            elif mode == 'vertex':
                raw = [int(j == (k + 1) // 2) for j in range(k)]
            else:
                raw = [j % 3 for j in range(k)]
            rows.append([F(x, sum(raw)) for x in raw])
        for rooted in (False, True):
            actual_value, actual_gradient = module.value_gradient(rows, costs, rooted)
            expected_value, canonical_gradient, count = independent(rows, costs, rooted)
            assert actual_value == expected_value, (n, mode, rooted, actual_value, expected_value)
            for actual, expected in zip(actual_gradient, canonical_gradient):
                assert all(a-actual[-1] == b-expected[-1] for a, b in zip(actual, expected)), (n, mode, rooted)
                entries += len(actual)
            trees += count
            cases += 1
receipt = {'cases': cases, 'literal_tree_evaluations': trees,
           'tangent_gradient_entries': entries, 'arithmetic': 'exact rational',
           'includes': ['rooted', 'unrooted', 'zero weights', 'one-hot vertices', 'signed asymmetric costs']}

print(json.dumps(receipt))
