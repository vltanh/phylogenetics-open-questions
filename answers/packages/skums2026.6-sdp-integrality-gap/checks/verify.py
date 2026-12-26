"""Check the exact feasible witnesses against the native numbered SDP constraints in the arXiv version."""

from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from certificate import additive_metric, aggregate, block_matrices, dyadic, expanded_matrix, primal_values


def psd_by_elimination(matrix):
    active = [row.copy() for row in matrix]
    for i in range(len(active)):
        pivot = active[i][i]
        if pivot < 0 or (not pivot and any(active[i][i + 1:])):
            return False
        if pivot:
            for j in range(i + 1, len(active)):
                if active[j][i]:
                    for l in range(i + 1, len(active)):
                        active[j][l] -= active[j][i] * active[i][l] / pivot
    return True


def witness(n, K):
    p, (z, s, q), packed = block_matrices(n, K)
    matrices = [expanded_matrix(n, row) for row in packed]
    Z = matrices[0]
    L = dyadic(K)
    assert all(0 <= x <= 1 for x in p) and sum(p) == 1    # (10)
    assert n * z[0] == 1                                 # (11)
    assert all(sum(row) == z[0] for row in Z)            # (12)
    for k, Y in enumerate(matrices):
        assert z[k] == sum(p[d] * dyadic(d) for d in range(k, K + 1))
        assert s[k] == sum(p[d] * dyadic(2*d) for d in range(k, K + 1))
        assert q[k] == sum(p[k:])                        # (6)–(9)
        assert all(sum(row) == dyadic(k) * z[k] for row in Y)  # (13)
        diag, within_a, within_b, cross = packed[k]
        if k > 0:
            assert not cross
            assert diag - within_a >= 0 and diag - within_b >= 0
            assert diag + 2 * within_a >= 0 and diag + (n - 4) * within_b >= 0
        assert all(x >= 0 for row in Y for x in row)      # (15)
        assert all(Y[i][i] == s[k] for i in range(n))     # (16)–(17)
        if k > 0:
            assert all(Y[i][j] <= matrices[k-1][i][j] for i in range(n) for j in range(n))
        assert q[k] * s[k] >= z[k] ** 2                  # (20)
        assert all(Y[i][j] <= Z[i][j] <= z[0] for i in range(n) for j in range(n))
    assert all(Z[i][j] == Z[j][i] for i in range(n) for j in range(n))
    diag, within_a, within_b, cross = packed[0]
    assert min(diag - within_a, diag - within_b, z[0] - n * cross, z[0]) >= 0
    levels_to_eliminate = range(K+1) if n <= 12 else (0, 1, 2, K // 2, K)
    for k in levels_to_eliminate:
        assert psd_by_elimination(matrices[k])           # (14)
    assert psd_by_elimination([[Q(1)] + [z[0]] * n] +
                              [[z[0]] + row for row in Z])    # (19)
    for i, j in combinations(range(n), 2):
        assert Z[i][j] <= z[0]/2 + L*z[0] - L/2           # (21)–(22)
        assert Z[i][j] >= max(2*L*z[0] - L**2, z[0] - Q(1, 4))  # (23)–(24)
    assert matrices[0] == Z                              # (25)
    D, unrooted_tree = additive_metric(n, K)
    assert all(D[i][j] > 0 for i, j in combinations(range(n), 2))
    assert all(D[i][j] <= D[i][h] + D[h][j]
               for i, j in combinations(range(n), 2) for h in range(n))
    values = primal_values(n, K)
    for rooted, (objective, lower) in zip((False, True), values, strict=True):
        W = expanded_matrix(n, aggregate(packed, rooted))
        mass = Q(1, 2) * (1 - z[0] if rooted else 1)
        assert all(row[i] == 1 and sum(row) == 1 + mass for i, row in enumerate(W))
        assert lower == (Q(1, 2) if rooted else unrooted_tree)
        assert 0 < objective <= (Q(25, 2) if rooted else 25) * L
        assert lower / objective >= 1 / (25 * L)
    return {"taxa": n, "height": K, "matrices_checked": K + 1,
            "rational_psd_eliminations": len(levels_to_eliminate) + 1,
            "unrooted_gap_floor": values[0][1] // values[0][0],
            "rooted_gap_floor": values[1][1] // values[1][0]}


def balanced_cuts():
    cases = 0
    for K in range(2, 13):
        n = 2 ** K
        for p in range(1, n // 2 + 1):
            ell = (n // p).bit_length() - 1
            x = Q(p * 2 ** ell, n)
            for rooted in (False, True):
                coefficients = ([1, 3] if rooted else [2, 2]) + [
                    3 * 4 ** (k - 1) for k in range(2, ell + 1)]
                computed = p * sum(beta * max(Q(0), dyadic(k) / n - Q(p, n*n))
                                   for k, beta in enumerate(coefficients))
                discount = Q(p, 2*n) if rooted else Q(0)
                assert computed == 3*x/2 - x*x - discount
                assert computed >= Q(1, 2) - discount
                if p & (p - 1) == 0:
                    assert computed == Q(1, 2) - discount
            cases += 1
    return cases


if __name__ == "__main__":
    print(json.dumps({"native_witnesses": [witness(n, K) for n, K in
                      ((6, 12), (12, 16), (32, 17), (32, 31), (37, 36), (48, 47))],
                      "balanced_cut_sizes_checked": balanced_cuts()}, indent=2))
