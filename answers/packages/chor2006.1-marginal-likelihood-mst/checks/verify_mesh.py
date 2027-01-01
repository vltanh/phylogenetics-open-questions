"""Exact rational tests of geometric rounding for doubly stochastic kernels."""

from bisect import bisect_right
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random

from verify_allocation import random_binary


def sample(r, denominator, rand):
    perms = [rand.sample(range(r), r) for _ in range(denominator)]
    return tuple(tuple(Q(sum(p[i] == j for p in perms), denominator)
                       for j in range(r)) for i in range(r))


def mesh(r, delta, eta):
    t = delta/r
    grid = [t]
    cap = 1-t
    while t < cap:
        t = min(cap, t + eta*min(t, 1-t))
        grid.append(t)
    return grid


def rounded(K, delta, eta, grid):
    r = len(K)
    target = tuple(tuple((1-delta)*a + delta/r for a in row) for row in K)
    lower = tuple(tuple(grid[bisect_right(grid, a)-1] for a in row) for row in target)
    rows = tuple(1-sum(row) for row in lower)
    cols = tuple(1-sum(col) for col in zip(*lower))
    s = sum(rows)
    assert min(rows) >= 0 and min(cols) >= 0 and s == sum(cols)
    result = tuple(tuple(b + rows[i]*cols[j]/s if s else b
                         for j, b in enumerate(row)) for i, row in enumerate(lower))
    assert all(sum(row) == 1 for row in result)
    assert all(sum(col) == 1 for col in zip(*result))
    for i, j in product(range(r), repeat=2):
        a = target[i][j]
        b = result[i][j]
        assert a-b <= 4*eta*b*(1-a)
    return target, result


def messages(m, r, edges, channels):
    result = {}
    for row in product(range(r), repeat=2*m-2):
        mass = prod(K[row[u]][row[v]] for (u, v), K in zip(edges, channels))
        x = row[:m]
        result[x] = result.get(x, 0) + mass
    assert sum(result.values()) == r
    return result


def verify():
    rand = Random(468)
    for r in (2, 3):
        for m in (2, 3, 4):
            for denominator, delta, eta in [(1,Q(1,8),Q(1,4)),
                                              (3,Q(1,1024),Q(1,16)),
                                              (7,Q(1,4096),Q(1,8))]:
                grid = mesh(r, delta, eta)
                edges, _ = random_binary(m, rand)
                Ks = [sample(r, denominator, rand) for _ in edges]
                smooth, fit = zip(*(rounded(K, delta, eta, grid) for K in Ks))
                first = messages(m, r, edges, Ks)
                target = messages(m, r, edges, smooth)
                out = messages(m, r, edges, fit)
                f = 1+8*eta
                for x, a in target.items():
                    assert a >= first[x]*(1-delta)**len(edges)
                    assert out[x]**f.denominator >= a**f.numerator
    for r in (2, 3, 5):
        delta = Q(1,2**100)
        eta = Q(1,10)
        grid = mesh(r, delta, eta)
        for den in (1, 9):
            rounded(sample(r, den, rand), delta, eta, grid)
    check_circulant()
    print("Exact smoothing and rounding bounds passed.")


def check_circulant():
    eta = Q(1, 64)
    r = 16 * eta.denominator**2
    t = Q(1, 2) / (1+eta)**1024
    grid = mesh(r, r*t, eta)
    a = (1+eta)/2 - eta**3/8
    c = 1-a-(r-2)*t
    b = grid[bisect_right(grid, a)-1]
    d = grid[bisect_right(grid, c)-1]
    assert b == Q(1, 2)
    fitted = b + (1-b-d-(r-2)*t)/r
    assert fitted < a * (1-2*eta*(1-a))
    assert a-fitted <= 4*eta*fitted*(1-a)


if __name__ == "__main__":
    verify()
