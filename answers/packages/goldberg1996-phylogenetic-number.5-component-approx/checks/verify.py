#!/usr/bin/env python3
"""Small exact checks of the shortcut and deterministic graphic rounding steps."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


def subsets(n):
    return [
        frozenset(v for v in range(n) if mask & (1 << v))
        for mask in range(1, 1 << n)
    ]


def cut(edge, subset):
    return (edge[0] in subset) != (edge[1] in subset)


def tree_from_prufer(code):
    live = set(range(len(code) + 2))
    edges = []
    for i, parent in enumerate(code):
        leaf = min(live.difference(code[i:]))
        edges.append(tuple(sorted((leaf, parent))))
        live.remove(leaf)
    edges.append(tuple(sorted(live)))
    return edges


def component_count(edges, subset):
    # Every induced subgraph of a tree is a forest.
    return len(subset) - sum(u in subset and v in subset for u, v in edges)


def tour(tree, n):
    graph = [[] for _ in range(n)]
    for u, v in tree:
        graph[u].append(v)
        graph[v].append(u)

    def visit(node, parent):
        yield node
        for child in graph[node]:
            if child != parent:
                yield from visit(child, node)
                yield node

    return list(visit(0, -1))


def check_tours(n):
    universe = frozenset(range(n))
    checked = 0
    for code in product(range(n), repeat=n - 2):
        tree = tree_from_prufer(code)
        walk = tour(tree, n)
        assert len(walk) == 2 * n - 1
        for terminals in subsets(n):
            order = list(dict.fromkeys(v for v in walk if v in terminals))
            path = list(zip(order, order[1:]))
            for state in subsets(n):
                original_crossings = sum(cut(edge, state) for edge in tree)
                walk_crossings = sum(cut(edge, state) for edge in zip(walk, walk[1:]))
                terminal_crossings = sum(cut(edge, state) for edge in path)
                assert terminal_crossings <= walk_crossings == 2 * original_crossings
                quotient = component_count(tree, state) + component_count(tree, universe - state)
                assert original_crossings + 1 == quotient
                checked += 1
    return checked


def potential(point, states):
    return sum(
        prod(1 + (base - 1) * point[edge] for edge in point if cut(edge, state)) / base**limit
        for state, base, limit in states
    )


def candidate_swaps(point, n):
    internal_edges = {
        state: [e for e in point if e[0] in state and e[1] in state]
        for state in subsets(n)
    }
    slack = {
        state: len(state) - 1 - sum(point[e] for e in edges)
        for state, edges in internal_edges.items()
    }
    assert all(s >= 0 for s in slack.values())
    fractional = [e for e in point if 0 < point[e] < 1]
    for up, down in combinations(fractional, 2):
        plus = point[down]
        minus = point[up]
        for state, edges in internal_edges.items():
            coefficient = (up in edges) - (down in edges)
            if coefficient == 1:
                plus = min(plus, slack[state])
            if coefficient == -1:
                minus = min(minus, slack[state])
        if plus > 0 and minus > 0:
            yield up, down, plus, minus


def check_rounding():
    n = 5
    common_tree = {(0, 1), (1, 4), (2, 3), (3, 4)}
    other_tree = {(0, 2), (0, 3), (1, 3), (3, 4)}
    point = {
        edge: Q(19, 20) * (edge in common_tree) + Q(1, 20) * (edge in other_tree)
        for edge in combinations(range(n), 2)
    }
    states = [(frozenset({0, 1}), Q(5), 2), (frozenset({2, 3}), Q(5), 2)]
    assert potential(point, states) < 1
    steps = 0
    while any(0 < x < 1 for x in point.values()):
        up, down, plus, minus = next(candidate_swaps(point, n))

        def shifted(amount):
            candidate = point.copy()
            candidate[up] += amount
            candidate[down] -= amount
            return candidate

        low, high = shifted(-minus), shifted(plus)
        assert (
            plus * potential(low, states) + minus * potential(high, states)
            <= (plus + minus) * potential(point, states)
        )
        point = min((low, high), key=lambda candidate: potential(candidate, states))
        assert all((20 * weight).denominator == 1 for weight in point.values())
        steps += 1
    tree = [edge for edge, weight in point.items() if weight == 1]
    assert len(tree) == n - 1
    assert component_count(tree, set(range(n))) == 1
    for state, _, limit in states:
        assert sum(cut(edge, state) for edge in tree) < limit
        assert component_count(tree, state) < limit
    assert steps > 0
    return steps


if __name__ == "__main__":
    checked = sum(check_tours(n) for n in range(2, 6))
    print(f"Checked {checked:,} small tree, terminal-set and state-cut combinations.")
    print(f"Exact sample rounding reached a feasible tree in {check_rounding()} steps.")
