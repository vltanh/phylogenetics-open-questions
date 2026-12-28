"""Exhaustive cut-flag checks on synthetic trees and binary columns."""

from fractions import Fraction as F
from itertools import product

from solver import column_constraints, cut_metadata, possible_flags, rooted_structure, solve
from verify import options, optimum, score


def end_flag(block, edge, direction):
    u, v = edge
    pairs = [(labels[u], labels[v]) for labels in block]
    start = max((i + 1 for i, pair in enumerate(pairs) if pair == (1, 1)), default=0)
    return (direction, 1 - direction) in pairs[start:]


def check_case(edges, columns, weights):
    structure = rooted_structure(edges)
    legal = [
        tuple(options(structure, data)) if any(data) else ((0,) * (len(edges) + 1),)
        for data in columns
    ]
    types = [column_constraints(data, edges, structure)[1] for data in columns]
    forward, backward = possible_flags(types, len(edges))
    live, credits = cut_metadata(types, weights)
    actual = solve(iter(columns), iter(edges), iter(weights))
    assert actual[0] == score(actual[1], edges, weights)
    assert actual[0] == optimum(columns, edges, weights, connected=False)
    assert all(result in allowed for result, allowed in zip(actual[1], legal, strict=True))
    for cut in range(len(columns) + 1):
        prefixes = tuple(product(*legal[:cut]))
        suffixes = tuple(product(*legal[cut:]))
        left = {p: tuple(end_flag(p, e, d) for e in edges for d in (0, 1)) for p in prefixes}
        right = {q: tuple(end_flag(q[::-1], e, d) for e in edges for d in (0, 1)) for q in suffixes}
        live_expected, credits_expected = [], []
        for e, w in enumerate(weights):
            for d in (0, 1):
                i = 2 * e + d
                l = {flags[i] for flags in left.values()}
                r = {flags[i] for flags in right.values()}
                assert set(forward[cut][e][d]) == l
                assert set(backward[cut][e][d]) == r
                if w[d] and len(l) == len(r) == 2:
                    live_expected.append((e, d))
                if w[d] and r == {True}:
                    credits_expected.append((e, d))
        assert live[cut] == tuple(live_expected)
        assert credits[cut] == tuple(credits_expected)
        for p, q in product(prefixes, suffixes):
            discount = sum(w[d] for e, w in enumerate(weights) for d in (0, 1)
                           if left[p][2 * e + d] and right[q][2 * e + d])
            assert score(p + q, edges, weights) == score(p, edges, weights) + score(q, edges, weights) - discount


def main():
    check_case([(3, 0), (3, 1), (1, 2), (1, 4)],
               ((0, 0, 0), (1, 0, 1), (0, 1, 0), (0, 0, 1), (1, 1, 1)),
               [(F(1, 3), 2, 0, 1), (2, 1, 1, 0), (0, 1, 3, 1), (1, 0, F(2, 7), 0)])
    check_case([(0, 1), (0, 2), (0, 3)], ((1, 1, 0), (0, 0, 1), (1, 1, 1)), [(1, 1, 0, 0)] * 3)
    check_case([], ((0,), (1,), (1,)), [])
    check_case([], (), [])
    edges = [(0, 1)]
    costs = [(1, 1, 1, 1)]
    invalid = (
        ([(1, 0)], edges, costs, None),
        ([(2,)], edges, costs, None),
        ([(1,)], [(0, 1), (2, 2)], costs * 2, None),
        ([(1,)], [(0, 1), (2, 3), (3, 2)], costs * 3, None),
        ([(1,)], [(0, 1), (2, 1)], costs * 2, None),
        ([(1,)], edges, [], None),
        ([(1,)], edges, [(-1, 1, 1, 1)], None),
        ([(1,)], edges, costs, []),
        ([(1,)], edges, costs, [0]),
        ([(1,)], edges, costs, [1, 1]),
    )
    for case in invalid:
        try:
            solve(*case)
        except ValueError:
            continue
        raise AssertionError("invalid alignment, tree, costs, or multiplicities accepted")
    print("Exact marginal flags and boundary scores agree with exhaustive completions.")


if __name__ == "__main__":
    main()
