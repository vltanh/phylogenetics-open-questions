#!/usr/bin/env python3
"""Enumerate the degree-three fiber of the specified 19-vertex binary tree."""

from itertools import combinations_with_replacement


PARENTS = (0, 0, 2, 2, 3, 3, 4, 4, 1, 1, 5, 5, 6, 6, 7, 7, 8, 8)
TARGET = (42, 0, 3, 9)


def column(labels):
    counts = [0] * 4
    for child, parent in enumerate(PARENTS, 1):
        transition = 2 * ((labels >> parent) & 1) + ((labels >> child) & 1)
        if transition == 1:
            return None
        counts[transition] += 1
    return tuple(counts)


def main():
    candidates = {column(labels) for labels in range(1 << 19)}
    face = sorted(c for c in candidates if c is not None)
    fiber = {
        (a, b, c)
        for a, b, c in combinations_with_replacement(face, 3)
        if tuple(x + y + z for x, y, z in zip(a, b, c)) == TARGET
    }
    a, b, c = (18, 0, 0, 0), (14, 0, 1, 3), (6, 0, 3, 9)
    assert fiber == {tuple(sorted((a, a, c))), (b, b, b)}
    print(f'{len(face)} face columns, exactly two disjoint cubic monomials at {TARGET}')


if __name__ == '__main__':
    main()
