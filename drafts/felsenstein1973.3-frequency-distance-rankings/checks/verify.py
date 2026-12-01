"""Exact aggregate-risk, topology and likelihood-ratio checks."""

from fractions import Fraction as F
from itertools import product
from math import isqrt
from distances import (
    chord_cmp,
    chord_score,
    compare,
    distribution,
    kur_score,
    orientations,
    profile_agreement_gap,
    summarize,
    transition,
)


def prove_root_enclosure(N, i, j):
    a = i * j
    b = (N - i) * (N - j)
    scale = 2**90
    lo = isqrt(a * scale**2) + isqrt(b * scale**2)
    return F(lo, scale), F(lo + 2, scale)


def score_comparisons():
    # Bound the two square roots independently and verify each determined order.
    for N in range(2, 15):
        pairs = [(i, j) for i in range(N + 1) for j in range(i, N + 1)]
        table = [
            (chord_score(N, *pair), prove_root_enclosure(N, *pair)) for pair in pairs
        ]
        for (x, (a, b)), (y, (c, d)) in product(table, repeat=2):
            order = chord_cmp(x, y)
            if b < c:
                assert order == -1
            if d < a:
                assert order == 1
            assert order == -chord_cmp(y, x)
    print(
        "Certified radical comparison against independent rational enclosures through 14 copies"
    )


def bench():
    gaps = [
        (F(11803308490625, 914039610015744), F(20151572040625, 514147280633856)),
        (F(-181984975, 15479341056), F(-6167305925, 156728328192)),
    ]
    for root, target in zip([1, 3], gaps):
        rows, disagreements = summarize(6, root, 2, 1)
        print(
            "six gene copies, root",
            root,
            "(success, exact-ML agreement)",
            [[float(x) for x in row] for row in rows],
        )
        assert tuple(rows[0][j] - rows[1][j] for j in (0, 1)) == target
        assert all(rows[3][j] >= max(rows[0][j], rows[1][j]) for j in (0, 1))
        assert len(disagreements) == 4 and all(
            len(a) == len(b) == 1 for d, a, b in disagreements
        )
        p, S = distribution(6, root, 2, 1)
        assert (
            sum(p) == 1
            and sum(sum(row) for row in S) == 1
            and all(sum(S[i]) == p[i] for i in range(7))
        )
        K = transition(6)
        for i, j in product(range(7), repeat=2):
            assert S[i][j] == sum(K[root][h] * K[h][i] * K[h][j] for h in range(7))
    p, S = distribution(6, 3, 2, 1)
    z = [p[x] * S[y][j] for x, y, j in orientations((1, 2, 2))]
    assert z[1] / z[0] == F(17759683, 17008750) > 1 and z[1] == z[2]
    for r in (1, 7):
        gap = profile_agreement_gap(14, r, 2, 1, 3)
        assert (
            F(37113, 1000000) < gap < F(37114, 1000000)
            if r == 1
            else -F(1611, 1000000) < gap < -F(1610, 1000000)
        )
        print(
            "14-copy finite profile search, root", r, "agreement difference", float(gap)
        )


if __name__ == "__main__":
    score_comparisons()
    bench()
