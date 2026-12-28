"""Verify exact paths and flows with finite synthetic graphs and observations."""
from fractions import Fraction as F
from itertools import product
from math import prod

from flow import edge_table, emitted_states, factored_trellis, solve


def source_weight(parameters, past, future):
    deletion, insertion, extend_d, extend_i = parameters
    result = F(1)
    for x, y in zip(past, future, strict=True):
        base = y % 3
        if x >= 3:
            result *= int(x - 3 == base)
        elif x != 0 and x == base:
            result *= extend_d if x == 1 else extend_i
        else:
            start = ((1-deletion)*(1-insertion), deletion, insertion)[x]
            result *= start * (1, 1-extend_d, 1-extend_i)[base]
    return result


def check_history_products():
    parents = (0, 0, 1, 1, 2, 2)
    start = (0,) * len(parents)
    parameters = (F(2, 7), F(1, 5), F(2, 3), F(3, 5))
    tables = [edge_table(*parameters) for _ in parents]
    columns = ({3: 1, 4: 1, 5: 0, 6: 0}, {3: 0, 4: 0, 5: 1, 6: 1},
               {3: 1, 5: 0, 6: 1})
    layers = [(start,), *(tuple(emitted_states(parents, col)) for col in columns), (start,)]
    arcs, _, _ = factored_trellis(layers, tables)
    weights = [prod(source_weight(parameters, s, t) for s, t in zip(path, path[1:]))
               for path in product(*layers)]
    assert solve(arcs, start, start, False)[0] == sum(weights)
    assert solve(arcs, start, start, True)[0] == max(weights) > 0


def check_scaled_unit_flows():
    edges = ((0, 1), (0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4))
    costs = (-3, 2, 1, -2, 9, 2, 6, -1)
    sink = 4

    def all_paths(v):
        if v == sink:
            yield ()
        for i, (a, b) in enumerate(edges):
            if a == v:
                for suffix in all_paths(b):
                    yield (i, *suffix)

    path_set = set(all_paths(0))
    optimum = min(sum(costs[e] for e in path) for path in path_set)
    found = False
    for vector in product(range(4), repeat=len(edges)):
        balance = [0] * (sink + 1)
        for (a, b), amount in zip(edges, vector, strict=True):
            balance[a] += amount
            balance[b] -= amount
        if balance != [3, 0, 0, 0, -3]:
            continue
        found = True
        assert sum(x*y for x, y in zip(vector, costs, strict=True)) >= 3 * optimum
        remaining = list(vector)
        mass = 0
        while mass < 3:
            v = 0
            path = []
            while v != sink:
                i = next(i for i, (a, _) in enumerate(edges) if a == v and remaining[i] > 0)
                path.append(i)
                v = edges[i][1]
            assert tuple(path) in path_set
            delta = min(remaining[i] for i in path)
            for i in path:
                remaining[i] -= delta
            mass += delta
        assert mass == 3 and not any(remaining)
    assert found


if __name__ == "__main__":
    check_history_products()
    check_scaled_unit_flows()
    print("PASS: explicit history products and exact scaled DAG flows with signed costs")
