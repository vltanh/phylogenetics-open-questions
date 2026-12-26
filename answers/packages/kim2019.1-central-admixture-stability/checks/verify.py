#!/usr/bin/env python3
"""Independent exact-rational NJ implementation and algebra/witness checks.

This is supplementary evidence. The general mathematical argument is in the
paper and the Lean proof draft. No floating-point LP result is trusted here.
"""
from fractions import Fraction as F
from itertools import combinations, permutations
from random import Random

PAIRS4 = list(combinations(range(4), 2))

def source(values):
    d = [[F(0) for _ in range(4)] for _ in range(4)]
    for (i, j), value in zip(PAIRS4, values):
        d[i][j] = d[j][i] = F(value)
    return d

def extend(d, weights, pendant=0):
    out = [row[:] + [F(0)] for row in d] + [[F(0)] * 5]
    for i in range(4):
        out[i][4] = out[4][i] = F(pendant) + sum(weights[j] * d[j][i] for j in range(4))
    return out

def q(d, i, j):
    return (len(d) - 2) * d[i][j] - sum(d[i]) - sum(d[j])

def minima(d):
    vals = {(i, j): q(d, i, j) for i, j in combinations(range(len(d)), 2)}
    m = min(vals.values())
    return [p for p, v in vals.items() if v == m]

def reduced(d, i, j, order):
    red = [[F(0)] * 4 for _ in range(4)]
    for a, b in combinations(range(3), 2):
        red[a][b] = red[b][a] = d[order[a]][order[b]]
    for a, k in enumerate(order):
        red[a][3] = red[3][a] = (d[i][k] + d[j][k] - d[i][j]) / 2
    return red

def scores(d):
    return [d[0][1] + d[2][3], d[0][2] + d[1][3], d[0][3] + d[1][2]]

def central_outputs(d):
    out = set()
    for i, j in minima(d):
        if 4 in (i, j):
            continue
        k, l = [x for x in range(4) if x not in (i, j)]
        r = reduced(d, i, j, [k, l, 4])
        if (0, 1) in minima(r):
            pairs = {frozenset((i, j)), frozenset((k, l))}
            for label, partner in enumerate([1, 2, 3]):
                if frozenset((0, partner)) in pairs:
                    out.add(label)
    return out

def strict_metric(d):
    n = len(d)
    return (
        all(d[i][i] == 0 for i in range(n))
        and all(d[i][j] == d[j][i] > 0 for i, j in combinations(range(n), 2))
        and all(d[i][j] < d[i][k] + d[k][j] for i, j, k in permutations(range(n), 3))
    )

def identities(d, t, h):
    full = extend(d, [t, 1 - t, F(0), F(0)], h)
    a = d[0][1]
    A, B, C = scores(d)
    rows = [
        ((0, 2), (1, 4), (2, 3), (0, 3), t, 2 - t, B, C),
        ((1, 3), (0, 4), (2, 3), (1, 2), 1 - t, 1 + t, B, C),
        ((0, 3), (1, 4), (2, 3), (0, 2), t, 2 - t, C, B),
        ((1, 2), (0, 4), (2, 3), (1, 3), 1 - t, 1 + t, C, B),
    ]
    for ij, kl, mn, op, u, w, x, y in rows:
        lhs = w * (x - A)
        rhs = u * (q(full, *ij) - q(full, *kl)) + (1 - u) * (q(full, *ij) - q(full, *mn))
        rhs -= 2 * t * (1 - t) * a
        assert lhs == rhs
        assert q(full, *ij) - q(full, *op) == w * (x - y)
    assert ((1 - t) * (q(full, 0, 1) - q(full, 0, 4))
            + t * (q(full, 0, 1) - q(full, 1, 4))) == 4 * t * (1 - t) * a
    for label in central_outputs(full):
        assert label != 0
        assert scores(d)[label] == min(scores(d))
    return full

def main():
    rng = Random(20191)
    cases = 0
    # Includes matrices with negative non-source entries, common pendant
    # offsets of either sign, and rational ties. Only the source distance
    # and interior mixture weight are assumed positive by the theorem.
    for _ in range(200):
        values = [rng.randrange(1, 10)] + [rng.randrange(-5, 10) for _ in range(5)]
        d = source(values)
        for t in [F(1, 10), F(1, 3), F(1, 2), F(2, 3), F(9, 10)]:
            h = F(rng.randrange(-4, 5), 3)
            identities(d, t, h)
            cases += 1
    d = source([23, 28, 37, 50, 24, 28])
    full = extend(d, [F(1, 3)] * 3 + [F(0)])
    assert scores(d) == [51, 52, 87]
    assert strict_metric(full)
    assert minima(full) == [(1, 3)]
    assert q(full, 1, 3) == -168
    assert q(full, 2, 3) == -F(500, 3)
    red = reduced(full, 1, 3, [0, 2, 4])
    assert scores(red) == [43, 44, 44]
    assert minima(red) == [(0, 1), (2, 3)]
    assert central_outputs(full) == {1}
    # Positive rescaling and common fifth pendant offsets preserve this trace.
    for c in [F(1, 100), F(1), F(100)]:
        for h in [F(0), F(1), F(100)]:
            ds = [[c * x for x in row] for row in d]
            assert central_outputs(extend(ds, [F(1, 3)] * 3 + [F(0)], h)) == {1}
    print(f"PASS: {cases} exact two-source cases and all four algebraic certificates")
    print("PASS: strict metric three-parent witness, both NJ steps, and 9 scaled/offset witnesses")
    print("Lean compilation and Comparator were not run.")

if __name__ == "__main__":
    main()
