"""Cross-check signed enumeration and terminal branch symmetries."""

import sys
from itertools import combinations, permutations
from math import comb, factorial
from pathlib import Path

import by_depth
import check_generators as direct

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from count import counts


def terminals(a):
    vertices = range(len(a))
    masks = [
        frozenset(sub)
        for size in range(1, len(a))
        for sub in combinations(vertices, size)
    ]
    arcs = [(i, j) for i in vertices for j in vertices for _ in range(a[i][j])]
    branches = set()
    for mask in masks:
        crossing = [(i, j) for i, j in arcs if (i in mask) != (j in mask)]
        if len(crossing) == 1 and crossing[0][1] in mask:
            branches.add(mask)
    return {s for s in branches if not any(t < s for t in branches)}


def orbit_weights(a, k):
    vertices = range(len(a))
    terms = terminals(a)
    assert bool(terms) != direct.valid_generator(a, k)
    assert all(not s & t for s, t in combinations(terms, 2))
    for s in terms:
        sub = [[a[i][j] for j in s] for i in s]
        j = direct.degrees(sub)[0].count(2)
        assert j > 0 and direct.valid_generator(sub, j)
    signs = set()
    for p in permutations(vertices):
        if any(a[i][j] != a[p[i]][p[j]] for i in vertices for j in vertices):
            continue
        for i in vertices:
            j = p[i]
            n = 1
            while i != j:
                j = p[j]
                n += 1
            assert n & (n - 1) == 0
        left = terms.copy()
        blocks = 0
        while left:
            blocks += 1
            start = left.pop()
            s = frozenset(p[i] for i in start)
            while s != start:
                left.remove(s)
                s = frozenset(p[i] for i in s)
        assert sum(comb(blocks, n) * (-1) ** n for n in range(blocks + 1)) == int(
            not terms
        )
        signs.add((-1) ** blocks)
    return signs


def main():
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    direct.main()
    # Multiplicity two forms a generator even when both arcs have the same endpoints.
    assert orbit_weights([[0, 2], [0, 0]], 1) == {1}
    # A symmetry swapping whole terminal generators contributes one negative sign.
    fork = [[0, 1, 1, 0, 0], [0, 0, 0, 2, 0], [0, 0, 0, 0, 2], [0] * 5, [0] * 5]
    assert orbit_weights(fork, 2) == {-1, 1}
    # The lower bridge alone determines the minimal branch.
    chain = [[0, 2, 0, 0], [0, 0, 1, 0], [0, 0, 0, 2], [0] * 4]
    assert orbit_weights(chain, 2) == {-1}
    assert orbit_weights(direct.matching((1, 0, 2)), 3) == {1}
    seq = counts(10)
    assert seq == by_depth.independent(10)
    assert seq[1:6] == [1, 4, 65, 1993, 91454]
    for k, n in enumerate(seq[1:], 1):
        b = sum(comb(k, s) * comb(3 * k - 1 + s, 2 * k) for s in range(k + 1))
        assert 2**k * factorial(k) * n <= factorial(2 * k) * b
        assert 2 * b <= 2**k * 12**k
        assert 2 * n <= min(48**k * factorial(k), (24 * k) ** k)
        assert factorial(k) <= 8 * n and n * factorial(k) <= comb(
            4 * k, 2 * k + 1
        ) * factorial(2 * k)
    print(
        "PASS direct isomorphism, deletion, terminal orbits, forward and reverse counting"
    )
    print("g(k) for k from 1 through 10", seq[1:])


if __name__ == "__main__":
    main()
