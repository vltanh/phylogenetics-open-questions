#!/usr/bin/env python3
"""Independent exact checks of greedy scores, WLS edge lengths, and query counts."""

from fractions import Fraction
from itertools import combinations
import os
from pathlib import Path
import random
import struct
import sys
from tempfile import TemporaryFile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from linear_bme import GreedyBME, edge, grow_bme


def path_pairs(adjacency, leaves):
    for a in range(leaves):
        stack = [(a, None, ())]
        while stack:
            node, parent, path = stack.pop()
            if node < leaves and node > a:
                yield a, node, path
            for child in adjacency[node]:
                if child != parent:
                    stack.append((child, node, (*path, edge(node, child))))


def inserted(adjacency, split, tip, n):
    result = {a: set(neighbors) for a, neighbors in adjacency.items()}
    a, b = split
    link = n + tip - 2
    result[a].remove(b)
    result[b].remove(a)
    result[a].add(link)
    result[b].add(link)
    result[link] = {a, b, tip}
    result[tip] = {link}
    return result


def weight(path):
    return Fraction(2, 2 ** len(path))


def score(adjacency, leaves, distance):
    return sum(weight(path) * distance(i, j) for i, j, path in path_pairs(adjacency, leaves))


def verify(n, distance):
    primary_reads = []
    def read(a, b):
        primary_reads.append((a, b))
        return distance(a, b)

    tree = GreedyBME(n, read)
    birth_paths = {}
    expected_cross_reads = 0
    for m in range(3, n + 1):
        paths = list(path_pairs(tree.adjacency, m))
        expected_loads = dict.fromkeys(tree.loads, 0)
        normal_equations = dict.fromkeys(tree.loads, 0)
        lengths = tree.fit_lengths()
        for i, j, path in paths:
            birth_paths.setdefault((i, j), len(path))
            fitted_distance = sum(lengths[e] for e in path)
            for e in path:
                expected_loads[e] += weight(path) * distance(i, j)
                normal_equations[e] += weight(path) * (fitted_distance - distance(i, j))
        assert tree.loads == expected_loads
        assert not any(normal_equations.values())
        assert sum(lengths.values()) == score(tree.adjacency, m, distance)
        assert tree.fit_lengths(neg_as_zero=True) == {e: max(0, x) for e, x in lengths.items()}
        if m == n:
            break
        best_edge = min(
            (score(inserted(tree.adjacency, e, m, n), m + 1, distance), e)
            for e in expected_loads
        )[1]
        cross_pairs = {(i, j) for i, j, path in paths if best_edge in path}
        reads_before = len(primary_reads)
        assert tree.step() == best_edge
        step_reads = primary_reads[reads_before:]
        assert step_reads[:m] == [(i, m) for i in range(m)]
        assert set(step_reads[m:]) == cross_pairs
        assert len(step_reads) == m + len(cross_pairs)
        expected_cross_reads += len(cross_pairs)

    assert tree.cross_reads == expected_cross_reads
    assert tree.cross_reads == sum(len(path) - birth_paths[i, j] for i, j, path in paths)
    assert len(primary_reads) == n * (n - 1) // 2 + tree.cross_reads
    return tree.cross_reads


def main():
    rng = random.Random(900252)
    cases = 0
    for n in range(3, 11):
        verify(n, lambda i, j: 0)
        verify(n, lambda i, j: 1)
        cases += 2
        for trial in range(6):
            matrix = {
                (i, j): Fraction(rng.randint(-3, 42), rng.randint(1, 9))
                for i, j in combinations(range(n), 2)
            }
            verify(n, lambda i, j: matrix[edge(i, j)])
            cases += 1

    # Exercise an input kept in a seekable file and no resident distance table.
    n = 38
    def value(i, j):
        return ((i - j) ** 2 + (i + j) * 42) % 1000

    with TemporaryFile() as backing:
        for i in range(n):
            backing.write(struct.pack(f"<{n}q", *(value(i, j) for j in range(n))))
        backing.flush()
        def file_distance(i, j):
            return struct.unpack("<q", os.pread(backing.fileno(), 8, 8 * (i * n + j)))[0]
        assert grow_bme(n, file_distance) == grow_bme(n, value)

    def binary_float(i, j):
        return ((i - j) ** 2 + 7 * (i + j)) / 10

    floating_tree = grow_bme(9, binary_float)
    exact_tree = grow_bme(9, lambda i, j: Fraction(binary_float(i, j)))
    assert all(isinstance(length, Fraction) for length in floating_tree[1].values())
    assert floating_tree == exact_tree

    print(f"PASS: {cases} exact oracle cases and one seekable-file case")


if __name__ == "__main__":
    main()
