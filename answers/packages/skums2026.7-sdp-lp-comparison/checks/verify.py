"""Check the quartet lift and exact cut formulas without an optimization solver."""

from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from comparison import balanced_levels, balanced_values, beta, quartet_values, quartet_witness


def quartets():
    p, levels = quartet_witness()
    z = sum(p[d - 1] / 2**d for d in range(1, 4))
    assert sum(p) == 1 and 4*z == 1
    L = Q(1, 8)
    for k, (diag, va, vb, cross) in enumerate(levels):
        depths = range(max(1, k), 4)
        first = sum(p[d - 1] / 2**d for d in depths)
        second = sum(p[d - 1] / 4**d for d in depths)
        mass = sum(p[d - 1] for d in depths)
        assert diag == second and mass * second >= first**2
        assert diag + va + 2*cross == first / 2**k
        assert va == vb and diag >= va and diag + va >= 2*cross >= 0
        if k == 0:
            assert diag + va + 2*cross == 4*z*z
            for entry in (va, vb, cross):
                assert L*(2*z-L) <= entry <= (Q(1, 2) + L)*z - L/2
                assert entry >= z - Q(1, 4)
        else:
            assert all(a >= b >= 0 for a, b in zip(levels[k - 1], levels[k], strict=True))
    within, cross = (sum(beta(False, k)*row[i] for k, row in enumerate(levels)) for i in (1, 3))
    assert (within, cross) == (Q(5, 16), Q(3, 32))
    cases = 0
    for costs in product(range(7), repeat=3):
        lp, sdp = quartet_values(costs)
        assert lp == min(sum(2*w*d for w, d in zip(row, costs, strict=True))
                         for row in ((Q(1, 4), Q(1, 8), Q(1, 8)),
                                     (Q(1, 8), Q(1, 4), Q(1, 8)),
                                     (Q(1, 8), Q(1, 8), Q(1, 4))))
        assert sdp == min(2*(within*costs[i] + cross*(sum(costs) - costs[i])) for i in range(3))
        assert 3*lp <= 4*sdp
        cases += 1
    return cases


def formula_checks():
    tested = 0
    for K in range(2, 13):
        n = 2**K
        for p in range(1, n//2 + 1):
            q = n-p
            levels = list(balanced_levels(K, p))
            assert levels[0][0] == levels[0][2] == levels[0][3] == 1
            for k, (d, u, v, c) in enumerate(levels):
                a = n//2**k
                assert d == 1 and 0 <= min(u, v, c) <= max(u, v, c) <= 1
                A, B = 1+(p-1)*u, 1+(q-1)*v
                assert A + q*c == B + p*c == a
                assert A*B >= p*q*c*c
                if k:
                    cols = range(4) if p > 1 else (0, 2, 3)
                    assert all(levels[k-1][i] >= levels[k][i] for i in cols)
            ell = (n//p).bit_length() - 1
            x = Q(p*2**ell, n)
            lp, sdp, tree = balanced_values(K, p)
            _, rooted_sdp, rooted_tree = balanced_values(K, p, True)
            assert lp == 1 <= sdp <= tree
            assert sdp == 3*x - 2*x*x <= Q(9, 8)
            assert rooted_sdp == sdp - Q(p, n)
            assert rooted_tree == tree - Q(p, n)
            tested += 1
    return tested


def brute_capped_trees():
    checked = 0
    for K in (2, 3, 4):
        n = 2**K
        scales = [Q(2*beta(False, k), n*n) for k in range(K+1)]
        for p in range(1, n//2+1):
            best = None
            for subset in combinations(range(n), p):
                score = Q(0)
                for k, weight in enumerate(scales):
                    a = n//2**k
                    counter = [0] * (n//a)
                    for label in subset:
                        counter[label//a] += 1
                    score += weight * sum(count * (a-count) for count in counter)
                if best is None or score < best:
                    best = score
                checked += 1
            assert best == balanced_values(K, p)[2]
    return checked


def asymptotic_examples():
    examples = []
    for K in (16, 32, 64, 128):
        zeros = int(K**0.5)
        alt = "01"*K
        p = int(("01" + "0"*zeros + alt)[:K], 2)
        q = int(("0" + "1"*zeros + alt)[:K], 2)
        _, s, t = balanced_values(K, p)
        _, rs, rt = balanced_values(K, q, True)
        examples.append({"height": K, "unrooted_gap_per_height": float(t/(s*K)),
                         "rooted_gap_per_height": float(rt/(rs*K))})
        for k in range(K):
            x = Q((p*2**k) % (2**K), 2**K)
            y = 2*x % 1
            assert Q(2, 3)*x*(1-x) + Q(1, 3)*y*(1-y) <= Q(2, 9)
    return examples


if __name__ == "__main__":
    print(json.dumps({"quartet_objectives": quartets(), "balanced_cut_sizes": formula_checks(),
                      "balanced_label_sets": brute_capped_trees(),
                      "alternating_examples": asymptotic_examples()}, indent=2))
