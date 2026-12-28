#!/usr/bin/env python3
"""Exact PD rarefaction transforms and decoders; Python standard library only.

Integers/Fractions are exact. Arithmetic operation counts do not include integer
bit costs. Empty or unobserved reference snips must first be removed as documented.
"""
from fractions import Fraction
from math import comb


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def rooted_curve(n, weights):
    """weights[c] = length with n-c distal marks, 0 <= c < n."""
    if len(weights) != n:
        raise ValueError("rooted spectrum must have n coefficients")
    weights = list(map(Fraction, weights))
    return [sum((w * (1 - Fraction(choose(c, m), choose(n, m)))
                 for c, w in enumerate(weights)), Fraction(0))
            for m in range(n+1)]


def recover_rooted(curve):
    """Recover all coefficients in O(n^2) rational operations from exact means."""
    n = len(curve)-1
    if n < 0 or (n >= 0 and Fraction(curve[0]) != 0):
        raise ValueError("curve must start at depth zero with mean zero")
    weights = [Fraction(0)] * n
    residual = [choose(n, m) * (Fraction(curve[n])-Fraction(curve[m]))
                for m in range(n)]
    for c in range(n-1, -1, -1):
        weights[c] = residual[c]
        for m in range(c):
            residual[m] -= weights[c] * choose(c, m)
    return weights


def unrooted_kernel(n, a, m):
    if m == 0:
        return Fraction(0)
    return 1 - Fraction(choose(a, m)+choose(n-a, m), choose(n, m))


def unrooted_curve(n, weights):
    """weights[a-1] = total length with smaller split side a."""
    if 2*len(weights) > n:
        raise ValueError("smaller-side support bound exceeds floor(n/2)")
    weights = list(map(Fraction, weights))
    return [sum((w * unrooted_kernel(n, a, m)
                 for a, w in enumerate(weights, 1)), Fraction(0))
            for m in range(n+1)]


def recover_unrooted_tail(n, h, means):
    """Only means[m] for n-h < m <= n are read, with 0 <= 2h <= n."""
    if n < 1 or h < 0 or 2*h > n:
        raise ValueError("require n >= 1 and 0 <= 2h <= n")
    if h == 0:
        return []
    length = Fraction(means[n])
    weights = []
    for a in range(1, h):
        m = n-a
        deficit = choose(n, m) * (length-Fraction(means[m]))
        deficit -= sum((w * choose(n-b, m)
                        for b, w in enumerate(weights, 1)), Fraction(0))
        weights.append(deficit)
    weights.append(length-sum(weights))
    return weights


def kernel_collision(n, h, depths):
    """Exhibit two distinct positive rational spectra invisible at given depths.

    This constructive RREF routine accompanies the dimension proof. It requires
    fewer than h observations, and returns exact strictly positive vectors.
    """
    if len(depths) >= h or 2*h > n or any(not 1 <= m <= n for m in depths):
        raise ValueError("require valid sample depths, M<h, and 2h<=n")
    matrix = [[unrooted_kernel(n, a, m) for a in range(1, h+1)] for m in depths]
    pivots = []
    row = 0
    for col in range(h):
        pivot = next((r for r in range(row, len(matrix)) if matrix[r][col]), None)
        if pivot is None:
            continue
        matrix[row], matrix[pivot] = matrix[pivot], matrix[row]
        scale = matrix[row][col]
        matrix[row] = [x/scale for x in matrix[row]]
        for r in range(len(matrix)):
            if r != row:
                factor = matrix[r][col]
                matrix[r] = [x-factor*y for x, y in zip(matrix[r], matrix[row])]
        pivots.append(col)
        row += 1
        if row == len(matrix):
            break
    free = next(c for c in range(h) if c not in pivots)
    direction = [Fraction(0)] * h
    direction[free] = 1
    for r, col in reversed(list(enumerate(pivots))):
        direction[col] = -sum(matrix[r][c]*direction[c]
                              for c in range(h) if c != col)
    first = [1+abs(x) for x in direction]
    second = [x+d for x, d in zip(first, direction)]
    return first, second


if __name__ == "__main__":
    n = 8
    weights = [Fraction(2), Fraction(3), Fraction(5), Fraction(7)]
    means = unrooted_curve(n, weights)
    tail = {m: means[m] for m in range(n-len(weights)+1, n+1)}
    print("n =", n, "; smaller-side spectrum =", list(map(str, weights)))
    print("Required mean values:", {m: str(v) for m, v in tail.items()})
    print("Recovered:", list(map(str, recover_unrooted_tail(n, len(weights), tail))))
    u, v = kernel_collision(n, len(weights), [2, 3, 8])
    print("Distinct positive spectra agreeing at depths 2, 3, 8:")
    print(list(map(str, u)), list(map(str, v)))
