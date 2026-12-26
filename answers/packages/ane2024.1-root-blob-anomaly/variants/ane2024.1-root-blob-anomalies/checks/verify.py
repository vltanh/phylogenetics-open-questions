#!/usr/bin/env python3
"""Independent exact checks for the finite-tree identities; not the proof.

Uses tree distances rather than the recursive Lean quartet definition.  All
arithmetic is rational.  The Lean development establishes the unrestricted
statements; these checks are intended to expose transcription/modeling errors.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product


@lru_cache(None)
def shapes(n):
    if n == 1:
        return (None,)
    return tuple((a, b) for k in range(1, n)
                 for a in shapes(k) for b in shapes(n-k))


def paths(tree, prefix=()):
    if tree is None:
        return [prefix]
    return paths(tree[0], prefix+(0,)) + paths(tree[1], prefix+(1,))


def lca(a, b):
    return next((i for i, (x, y) in enumerate(zip(a, b)) if x != y),
                min(len(a), len(b)))


def distance(a, b):
    return len(a) + len(b) - 2*lca(a, b)


def quartet(a, b, c, d):
    sums = (distance(a, b)+distance(c, d),
            distance(a, c)+distance(b, d),
            distance(a, d)+distance(b, c))
    if sums[0] == sums[1] == sums[2]:
        return F(1, 3)
    assert sum(s == min(sums) for s in sums) == 1
    return F(sums[0] == min(sums))


def triple(a, b, c):
    depths = (lca(a, b), lca(a, c), lca(b, c))
    if depths[0] == depths[1] == depths[2]:
        return F(1, 3)
    return F(depths[0] == max(depths))


def assert_psd(matrix):
    """Exact rational LDL elimination, with the zero-pivot condition checked."""
    a = [row[:] for row in matrix]
    for k in range(len(a)):
        pivot = a[k][k]
        assert pivot >= 0, (k, pivot, matrix)
        if pivot == 0:
            assert all(a[k][j] == 0 for j in range(k+1, len(a)))
            continue
        for i in range(k+1, len(a)):
            for j in range(i, len(a)):
                a[i][j] -= a[i][k]*a[k][j]/pivot
                a[j][i] = a[i][j]


def average(leaves, mu, nu):
    return sum(mu[a]*mu[b]*nu[c]*nu[d]*quartet(leaves[a], leaves[b],
                                                leaves[c], leaves[d])
               for a, b, c, d in product(range(len(leaves)), repeat=4))


def verify():
    tree_count = matrix_count = collision_count = 0
    for n in range(1, 6):
        for tree in shapes(n):
            leaves = paths(tree)
            for a, b, c, d in product(leaves, repeat=4):
                q = quartet(a, b, c, d)
                assert q == quartet(b, a, c, d)
                assert q == quartet(a, b, d, c)
                assert q == quartet(c, d, a, b)
                assert q + quartet(a, c, b, d) + quartet(a, d, b, c) == 1
            for a in leaves:
                assert_psd([[triple(c, d, a) for d in leaves] for c in leaves])
            for a, b in product(leaves, repeat=2):
                k = [[quartet(a, b, c, d) for d in leaves] for c in leaves]
                residual = [[k[i][j]-triple(a, b, c)*triple(a, b, d)
                             for j, d in enumerate(leaves)]
                            for i, c in enumerate(leaves)]
                assert_psd(k)
                assert_psd(residual)
                matrix_count += 2
            mu = [F(i+1, n*(n+1)//2) for i in range(n)]
            nu = list(reversed(mu))
            assert average(leaves, mu, nu) >= F(1, 3)
            tree_count += 1

    for m in (2, 3):
        for tree in shapes(2*m):
            leaves = paths(tree)
            mu = [F(1, m)]*m + [F(0)]*m
            nu = [F(0)]*m + [F(1, m)]*m
            distinct = sum(quartet(leaves[a], leaves[b], leaves[c], leaves[d])
                           for a in range(m) for b in range(m) if a != b
                           for c in range(m, 2*m) for d in range(m, 2*m)
                           if c != d) / F(m*m*(m-1)*(m-1))
            collision = F(2, m)-F(1, m*m)
            assert average(leaves, mu, nu) == collision+(1-collision)*distinct
            collision_count += 1
    print(f"PASS: {tree_count} rooted shapes, {matrix_count} exact PSD matrices, "
          f"{collision_count} collision identities; quartet symmetries and normalization.")


if __name__ == "__main__":
    verify()
