#!/usr/bin/env python3
"""Compute face columns from all binary vertex assignments of the example trees."""

from collections import Counter
from itertools import combinations_with_replacement


BINARY_PARENTS = (0, 0, 2, 2, 3, 3, 4, 4, 1, 1, 5, 5, 6, 6, 7, 7, 8, 8)


def regular_parents(d):
    return (0, 0, 0, 3) + (0,) * (d - 3) + (1,) * d + (2,) * d + (3,) * (d - 1) + (4,) * d


def face_columns(parents, arity):
    width = len(parents) + 1
    outdegree = Counter(parents)
    assert all(d == arity for d in outdegree.values())
    columns = Counter()
    for labels in range(1 << width):
        if any((labels >> child) & 1 and not (labels >> parent) & 1
               for child, parent in enumerate(parents, 1)):
            continue
        ones_internal = sum((labels >> i) & 1 for i in outdegree)
        ones_edges = sum(((labels >> child) & (labels >> parent)) & 1
                         for child, parent in enumerate(parents, 1))
        columns[ones_internal, ones_edges] += 1
    return columns


def exact_fiber(columns, target):
    return {
        (a, b, c)
        for a, b, c in combinations_with_replacement(sorted(columns), 3)
        if (a[0] + b[0] + c[0], a[1] + b[1] + c[1]) == target
    }


def check(parents, arity, target, isolated, expected, maxima):
    columns = face_columns(parents, arity)
    expected_columns = {(0, 0)}
    for k, maximum in enumerate(maxima, 1):
        expected_columns.update((k, j) for j in range(k - 1, maximum + 1))
    assert set(columns) == expected_columns
    actual = exact_fiber(columns, target)
    assert actual == expected | {isolated}
    assert all(set(other).isdisjoint(isolated) for other in expected)
    print(
        f'arity {arity}, {len(parents) + 1} vertices, '
        f'{1 << (len(parents) + 1)} assignments, {len(columns)} face columns, '
        f'cubic fiber {sorted(actual)}'
    )


if __name__ == '__main__':
    check(BINARY_PARENTS, 2, (6, 9), ((2, 3),) * 3, {((0, 0), (0, 0), (6, 9))},
          [0, 3, 4, 5, 8, 11, 12, 15, 18])
    for d in (3, 4):
        check(regular_parents(d), d, (9, 9 * d - 3), ((3, 3 * d - 1),) * 3,
              {((0, 0), (4, 4 * d - 3 + t), (5, 5 * d - t)) for t in range(3)},
              [d - 3, 2 * d - 2, 3 * d - 1, 4 * d - 1, 5 * d])
