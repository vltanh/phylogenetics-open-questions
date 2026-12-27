#!/usr/bin/env python3
"""Check the search objective through unrooted graphs and additive distances."""
from collections import deque
from fractions import Fraction
from itertools import combinations, product
from random import Random
import json

from search import internal, minimum_and_count, quartet, roots, search, trees, unit, witness


def graph_data(tree):
    graph = {0: []}
    next_node = -1

    def build(node):
        nonlocal next_node
        if isinstance(node, int):
            graph[node] = []
            return node
        vertex = next_node
        next_node -= 1
        graph[vertex] = []
        for child in node:
            endpoint = build(child)
            graph[vertex].append(endpoint)
            graph[endpoint].append(vertex)
        return vertex

    root = build(tree)
    graph[0].append(root)
    graph[root].append(0)
    leaves = sorted(x for x in graph if x >= 0)
    distances = {}
    for a in leaves:
        queue = deque([(a, 0)])
        seen = {a}
        while queue:
            v, depth = queue.popleft()
            if v >= 0:
                distances[a, v] = depth
            for w in graph[v]:
                if w not in seen:
                    seen.add(w)
                    queue.append((w, depth + 1))
    codes = {}
    for q in combinations(leaves, 4):
        a, b, c, d = q
        sums = [distances[a, b] + distances[c, d],
                distances[a, c] + distances[b, d],
                distances[a, d] + distances[b, c]]
        best = min(sums)
        assert sums.count(best) == 1
        codes[q] = sums.index(best)
    signature = tuple(distances[a, b] for a, b in combinations(leaves, 2))
    return signature, codes


def main():
    full = trees(7)
    rows = [graph_data(tree) for tree in full]
    assert len(full) == 945 == len({signature for signature, _ in rows})
    for tree, (_, codes) in zip(full, rows):
        assert all(quartet(tree, q) == value for q, value in codes.items())
    rng = Random(4801)
    quartets = list(combinations(range(7), 4))
    restricted_checks = 0
    acceptance_checks = 0
    for trial in range(18):
        data = {q: (unit(rng.randrange(3)) if trial < 10
                    else tuple(rng.randrange(5) for _ in range(3))) for q in quartets}
        values = [sum(data[q][value] for q, value in codes.items()) for _, codes in rows]
        assert values == [internal(tree, data) for tree in full]
        budget = min(values) + trial % 3 - 1
        expected = {tree for tree, value in zip(full, values) if value <= budget}
        for lookahead in [False, True]:
            assert set(search(7, data, budget, lookahead)[0]) == expected
            acceptance_checks += 1
        for index, base in enumerate(roots()):
            selected = rows[index * 315:(index + 1) * 315]
            costs = [sum(data[q][value] for q, value in codes.items()
                         if len(set(q).intersection(range(4))) >= 3) for _, codes in selected]
            assert minimum_and_count(base, 7, data) == (min(costs), costs.count(min(costs)))
            restricted_checks += 1
    witnesses = []
    for outsiders in range(1, 4):
        data = witness(outsiders)
        costs = [sum(data[q][value] for q, value in graph_data(tree)[1].items())
                 for tree in trees(outsiders + 4)]
        assert min(costs) == 2 * outsiders
        witnesses.append({"outsiders": outsiders, "trees": len(costs), "optimum": min(costs)})
    quintet_rows = [tuple(graph_data(tree)[1].values()) for tree in trees(5)]
    assert len(set(quintet_rows)) == 15
    beta = Fraction(15223, 5000)
    branching_sums = []
    for vector in product(range(3), repeat=5):
        if vector in quintet_rows:
            continue
        distances = [sum(a != b for a, b in zip(vector, row)) for row in quintet_rows]
        assert min(distances) >= 1
        branching_sums.append(sum(beta ** (-distance) for distance in distances))
    assert len(branching_sums) == 228 and max(branching_sums) < 1
    print(json.dumps({"status": "PASS", "independent_unrooted_graphs": len(rows),
                      "distance_quartet_checks": len(rows) * len(quartets),
                      "complete_tables": 18, "accepted_set_checks": acceptance_checks,
                      "restricted_minimum_and_tie_checks": restricted_checks,
                      "complete_witness_optima": witnesses,
                      "published_2010_branching_vectors": len(branching_sums),
                      "published_beta": str(beta),
                      "maximum_branching_sum": str(max(branching_sums))}, indent=2))


if __name__ == "__main__":
    main()
