"""Compare class cutoffs and weighted coverage against enumerated emitting paths."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import ceil, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from confidence import ConfidenceSet, check


def enumerate_paths(left, right, arcs, state, ends, i=0, j=0):
    if i == len(left) and j == len(right):
        if state in ends:
            yield (), state
        return
    for index, (origin, dest, a, b) in enumerate(arcs):
        if origin == state and left.startswith(a, i) and right.startswith(b, j):
            for path, last in enumerate_paths(left, right, arcs, dest, ends, i + len(a), j + len(b)):
                yield (index, *path), last


def trace(steps):
    i = j = 0
    result = set()
    for di, dj in steps:
        result.add(((i, j), (i + di, j + dj)))
        i += di
        j += dj
    return result


def verify():
    arcs = [(0, 0, "A", ""), (0, 1, "", "A"), (0, 1, "", "A"),
            (1, 1, "A", ""), (1, 0, "", "A"), (0, 1, "A", "A"),
            (1, 0, "A", "A")]
    ends = {0, 1}
    weights = [Fraction(1, 3), Fraction(1, 5), Fraction(0), Fraction(2, 7),
               Fraction(1, 4), Fraction(1, 7), Fraction(1, 6)]
    terminal = {0: Fraction(1, 9), 1: Fraction(1, 8)}
    for m, n in product(range(5), repeat=2):
        left, right = "A" * m, "A" * n
        center = [(1, 1)] * min(m, n) + [(1, 0)] * max(0, m - n) + [(0, 1)] * max(0, n - m)
        center_trace = trace(center)
        groups = defaultdict(list)
        masses = {}
        for path, end in enumerate_paths(left, right, arcs, 0, ends):
            steps = [(len(arcs[k][2]), len(arcs[k][3])) for k in path]
            distance = len(trace(steps) ^ center_trace)
            groups[end, tuple(sorted(Counter(path).items()))].append((distance, path))
            masses[path] = terminal[end] * prod(weights[k] for k in path)
        for nominal in (Fraction(1, 3), Fraction(19, 20), Fraction(1)):
            region = ConfidenceSet(left, right, arcs, 0, ends, center, nominal)
            expected = set()
            for group in groups.values():
                assert len({masses[p] for _, p in group}) == 1
                expected.update(p for _, p in sorted(group)[:ceil(nominal * len(group))])
            actual = {path for path in masses if region.accepts(path)}
            assert actual == expected
            assert sum(masses[p] for p in actual) >= nominal * sum(masses.values())
            assert not region.accepts((len(arcs),))
    print("Exact class membership, lexical boundaries and conditional masses agree.")


if __name__ == "__main__":
    check()
    verify()
