"""Exact finite-sample transforms for pair-rate-one binary mergers."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, factorial


def _inputs(n, theta, p, z):
    if n < 2 or theta < 0:
        raise ValueError("Require n >= 2 and theta >= 0")
    p = tuple(map(F, p))
    if min(p, default=-1) < 0 or sum(p) != 1:
        raise ValueError("Use a probability vector")
    z = (F(1),) * (n - 1) if z is None else tuple(map(F, z))
    if len(z) != n - 1 or any(t < 0 or t > 1 for t in z):
        raise ValueError("Use a PGF argument in the unit cube")
    return F(theta) / 2, p, z


def event_pgf(n, theta, z):
    """Joint transform of the counts by descendant size, starting at tips."""
    r, _, z = _inputs(n, theta, (1,), z)

    @cache
    def evaluate(sizes):
        if len(sizes) == 1:
            return F(1)
        numerator = 0
        for i, j in combinations(range(len(sizes)), 2):
            other = [v for h, v in enumerate(sizes) if h not in (i, j)]
            numerator += evaluate(tuple(sorted(other + [sizes[i] + sizes[j]])))
        fee = r * sum(1 - z[v - 1] for v in sizes)
        return numerator / (comb(len(sizes), 2) + fee)

    return evaluate((1,) * n)


def agreement(n, theta, p):
    """Probability that the event spectrum equals the root-relative site spectrum."""
    r, p, _ = _inputs(n, theta, p, None)
    length = len(p)
    sym = [F(1)] + [F(0)] * length
    for x in p:
        for j in range(length, 0, -1):
            sym[j] += x * sym[j - 1]
    coeff = [F(1)] + [F(0)] * length
    for k in range(1, n):
        decay = 2 * r / (k + 2 * r)
        for j in range(length + 1):
            coeff[j] *= 1 - decay
            if j:
                coeff[j] += decay * coeff[j - 1]
    return sum(factorial(j) * sym[j] * coeff[j] for j in range(length + 1))


def _solve(matrix, vector):
    """Elimination for a symmetric strictly diagonally dominant positive system."""
    for i, row in enumerate(matrix):
        assert row[i] > 0
        for j in range(i + 1, len(row)):
            if matrix[j][i]:
                scale = matrix[j][i] / row[i]
                for t in range(i, len(row)):
                    matrix[j][t] -= scale * row[t]
                vector[j] -= scale * vector[i]
    for i in reversed(range(len(vector))):
        row = matrix[i]
        rest = sum(row[j] * vector[j] for j in range(i + 1, len(row)))
        vector[i] = (vector[i] - rest) / row[i]
    return vector


def binary(n, theta, p, z=None):
    """Return E[z^xi 1{tip strings=x}] indexed by tuples of binary strings.

    The root is zero. Bit j of each tip string represents site j.
    Use small inputs. The final matrix has dimension 2**(n*len(p)).
    """
    r, p, z = _inputs(n, theta, p, z)

    @cache
    def solve(blocks):
        k = len(blocks)
        if k == 1:
            return {(0,): F(1)}
        ix = {x: i for i, x in enumerate(product(range(1 << len(p)), repeat=k))}
        rhs = [F(0)] * len(ix)
        for i, j in combinations(range(k), 2):
            parent = list(blocks)
            parent[i] |= parent.pop(j)
            for state, weight in solve(tuple(parent)).items():
                x = state[:j] + (state[i],) + state[j:]
                rhs[ix[x]] += weight
        matrix = [[F(0)] * len(ix) for _ in ix]
        for x, index in ix.items():
            row = matrix[index]
            row[index] = comb(k, 2) + k * r
            for i, block in enumerate(blocks):
                factor = r * z[block.bit_count() - 1]
                for j, prob in enumerate(p):
                    flip = x[:i] + (x[i] ^ (1 << j),) + x[i + 1:]
                    row[ix[flip]] -= factor * prob
        return dict(zip(ix, _solve(matrix, rhs), strict=True))

    return solve(tuple(1 << i for i in range(n)))


def observed(pattern, length):
    """Histogram of counts of nonroot tips, omitting both endpoints."""
    counts = [0] * (len(pattern) - 1)
    for j in range(length):
        freq = sum((x >> j) & 1 for x in pattern)
        if 0 < freq < len(pattern):
            counts[freq - 1] += 1
    return tuple(counts)
