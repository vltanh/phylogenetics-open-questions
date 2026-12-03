"""Independent direct-score and exhaustive checks of the cut algorithm."""

from itertools import product
from random import Random

from solver import column_constraints, rooted_structure, solve


def score(columns, edges, costs):
    total = 0
    for (u, v), weights in zip(edges, costs):
        count = [0, 0]
        for labeling in (*columns, (1,) * (len(edges) + 1)):
            a, b = labeling[u], labeling[v]
            if a == b == 1:
                total += sum((weights[d] + weights[d + 2] * count[d]) if count[d] else 0
                             for d in (0, 1))
                count = [0, 0]
            elif a != b:
                count[0 if b else 1] += 1
    return total


def components(graph, chosen):
    unseen = set(chosen)
    while unseen:
        root = unseen.pop()
        reached = {root}
        stack = [root]
        while stack:
            u = stack.pop()
            fresh = set(graph[u]) & unseen
            unseen.difference_update(fresh)
            reached.update(fresh)
            stack.extend(fresh)
        yield reached


def options(structure, column, connected=True):
    _, adj, order, leaves = structure
    fixed = dict(zip(leaves, column))
    on = {u for u in fixed if fixed[u]}
    for labeling in product((0, 1), repeat=len(order)):
        if any(labeling[u] != fixed[u] for u in fixed):
            continue
        sets = list(components(adj, {u for u, bit in enumerate(labeling) if bit}))
        if (connected and len(sets) <= 1) or (
            not connected and (not on or any(on <= part for part in sets))
        ):
            yield labeling


def optimum(columns, edges, costs, connected=True):
    structure = rooted_structure(edges)
    return min(score(tuple(labels), edges, costs)
               for labels in product(*(tuple(options(structure, col, connected)) for col in columns)))


def small_checks():
    edges = [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6)]
    structure = rooted_structure(edges)
    leaf_columns = list(product((0, 1), repeat=4))
    for col in leaf_columns:
        _, allowed = column_constraints(col, edges, structure)
        assignments = tuple(options(structure, col))
        for e, (u, v) in enumerate(edges):
            expect = {2 * labeling[u] + labeling[v] for labeling in assignments}
            if not any(col):
                # Trimming chooses the empty support when no leaf is present.
                expect = {0}
            assert set(allowed[e]) == expect
    rng = Random(20261203)
    unit = [(1, 1, 0, 0)] * len(edges)
    cases = [(columns, unit) for columns in product(leaf_columns, repeat=2)]
    for _ in range(120):
        columns = tuple(rng.choices(leaf_columns, k=3))
        costs = [tuple(rng.randrange(5) for _ in range(4)) for _ in edges]
        cases.append((columns, costs))
    for columns, costs in cases:
        value, solution, _ = solve(columns, edges, costs)
        assert value == optimum(columns, edges, costs)
        assert value == optimum(columns, edges, costs, connected=False)
        assert score(solution, edges, costs) == value
        for col, labeling in zip(columns, solution):
            assert labeling in tuple(options(structure, col))
    for _ in range(40):
        a, b, c = rng.choices(leaf_columns, k=3)
        costs = [tuple(rng.randrange(5) for _ in range(4)) for _ in edges]
        expanded = (a, b, b, c)
        assert solve(expanded, edges, costs)[0] == solve((a, b, c), edges, costs, [1, 2, 1])[0]
        assert optimum(expanded, edges, costs) == solve(expanded, edges, costs)[0]
    return len(cases)


def obstruction():
    edges = [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6)]
    columns = ((0, 1, 0, 1), (0, 0, 0, 1), (1, 0, 1, 0))
    unit = [(1, 1, 0, 0)] * len(edges)
    left = solve(columns[:1], edges, unit)
    right = solve(columns[1:], edges, unit)
    full = solve(columns, edges, unit)
    assert (left[0], right[0], full[0]) == (2, 3, 4)
    assert optimum(columns, edges, unit, connected=False) == 4
    assert score(left[1] + right[1], edges, unit) == 5
    assert full[2][1] == 0
    assert right[1][0][:3] == (0, 0, 0)
    assert full[1][1][:3] == (1, 1, 1)
    for B in (2, 10, 100):
        costs = [(1, B + 2, 0, 0), (B + 2, 1, 0, 0), (1, B, 0, 0),
                 (1, 1, 0, 0), (1, 1, 0, 0), (B, 1, 0, 0)]
        left = solve(columns[:1], edges, costs)
        right = solve(columns[1:], edges, costs)
        full = solve(columns, edges, costs)
        assert (left[0], right[0], full[0]) == (B + 1, B + 2, B + 3)
        assert optimum(columns, edges, costs, connected=False) == B + 3
        assert score(left[1] + right[1], edges, costs) - full[0] == B


def split_cases():
    for n in (5, 8, 15, 30):
        # Heap indexing gives a full rooted binary tree.
        edges = [(u, 2 * u + step) for u in range(n) for step in (1, 2)]
        structure = rooted_structure(edges)
        children, _, _, leaves = structure
        left = {3}
        stack = [3]
        while stack:
            for child, _ in children[stack.pop()]:
                left.add(child)
                stack.append(child)
        columns = [tuple(u in left for u in leaves), tuple(u not in left for u in leaves)]
        costs = [(1, 1, 0, 0)] * len(edges)
        central_edge = edges.index((1, 3))
        edge_types = [column_constraints(col, edges, structure)[1] for col in columns]
        assert any(0 < code < 3 for code in edge_types[0][central_edge])
        assert any(0 < code < 3 for code in edge_types[1][central_edge])
        full = solve(columns, edges, costs)
        assert full[2] == (0, 0, 0)
        assert full[0] == sum(solve((column,), edges, costs)[0] for column in columns)


if __name__ == "__main__":
    count = small_checks()
    obstruction()
    split_cases()
    print(f"{count} exact weak/connected optima, 40 affine run compressions, and 16 edge-mask checks")
    print("Unit cut obstruction, 3 near-sharp weighted cases, and 4 width-zero split trees checked")
