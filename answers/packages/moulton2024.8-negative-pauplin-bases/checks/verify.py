#!/usr/bin/env python3
"""Exact independent cut-matrix checks; standard library only."""
from fractions import Fraction as F
from itertools import combinations
from random import Random
import json
from pathlib import Path


def cuts_for_family(n):
    assert n >= 3
    omitted = {(0, 1), (0, 2), (1, 2)} | {(0, i) for i in range(3, n)}
    pairs = list(combinations(range(n), 2))
    selected = [p for p in pairs if p not in omitted]
    return [{i} for i in range(n)] + [set(p) for p in selected], pairs, selected


def matrix(cuts, pairs):
    return [[F((x in cut) != (y in cut)) for x, y in pairs] for cut in cuts]


def solve(A, rhs):
    n = len(rhs)
    a = [[F(x) for x in row] + [F(y)] for row, y in zip(A, rhs)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if a[i][j]), None)
        if pivot is None:
            return None
        a[j], a[pivot] = a[pivot], a[j]
        p = a[j][j]
        a[j] = [v / p for v in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                q = a[i][j]
                a[i] = [v - q * w for v, w in zip(a[i], a[j])]
    return [row[-1] for row in a]


def mul(A, v):
    return [sum((x * y for x, y in zip(row, v)), F(0)) for row in A]


def displayed_vector(n, pairs):
    answer = {}
    for i, j in pairs:
        if (i, j) in ((0, 1), (0, 2)):
            t = F((n - 3) * (n - 4) + 2, 4)
        elif (i, j) == (1, 2):
            t = -F((n - 1) * (n - 4), 4)
        elif i == 0:
            t = F(4 - n, 2)
        else:
            t = F(1, 2)
        answer[i, j] = t
    return [answer[p] for p in pairs]


def reconstruct(n, selected, rhs):
    degrees = rhs[:n]
    t = {p: (degrees[p[0]] + degrees[p[1]] - z) / 2
         for p, z in zip(selected, rhs[n:])}
    for i in range(3, n):
        t[0, i] = degrees[i] - sum(t[min(i, j), max(i, j)]
                                           for j in range(1, n) if j != i)
    A = degrees[0] - sum(t[0, i] for i in range(3, n))
    B = degrees[1] - sum(t[1, i] for i in range(3, n))
    C = degrees[2] - sum(t[2, i] for i in range(3, n))
    t[0, 1] = (A + B - C) / 2
    t[0, 2] = (A + C - B) / 2
    t[1, 2] = (B + C - A) / 2
    return t


def gamma(cuts, pairs, t, n):
    return [[sum((w for (u, v), w in zip(pairs, t)
                  if ((u in A) != (v in A)) and x in (u, v)), F(0)) / 2
             for x in range(n)] for A in cuts]


def canonical(A, n):
    m = sum(1 << i for i in A)
    return min(m, ((1 << n) - 1) ^ m)


def run():
    random = Random(20261129)
    family = []
    inverse_cases = 0
    for n in range(3, 15):
        cuts, pairs, selected = cuts_for_family(n)
        assert len(cuts) == len(pairs) == n * (n - 1) // 2
        assert len({canonical(A, n) for A in cuts}) == len(cuts)
        M = matrix(cuts, pairs)
        explicit = displayed_vector(n, pairs)
        assert mul(M, explicit) == [1] * len(cuts)
        if n <= 10:
            assert solve(M, [1] * len(cuts)) == explicit
        G = gamma(cuts, pairs, explicit, n)
        assert all(sum(row) == 1 for row in G)
        assert G[1][2] == -F((n - 1) * (n - 4), 8)
        if n >= 5:
            assert G[1][2] < 0
            # Strictly positive normalized weights, independently evaluated.
            B = sum(row[2] for row in G)
            c0 = G[1][2]
            eps = -c0 / (2 * (1 + abs(B)))
            denominator = 1 + len(cuts) * eps
            weights = [(F(i == 1) + eps) / denominator for i in range(len(cuts))]
            assert all(w > 0 for w in weights) and sum(weights) == 1
            assert sum(w * row[2] for w, row in zip(weights, G)) < 0
        for _ in range(12):
            rhs = [F(random.randrange(-9, 10), random.randrange(1, 8)) for _ in cuts]
            recovered = reconstruct(n, selected, rhs)
            v = [recovered[p] for p in pairs]
            assert mul(M, v) == rhs
            inverse_cases += 1
        family.append({"taxa": n, "splits": len(cuts), "bad_coefficient": str(G[1][2])})

    # All maximum bases on four taxa, with no singleton-presence assumption.
    n = 4
    allcuts = [{i for i in range(n) if mask >> i & 1} for mask in range(1, 1 << (n-1))]
    pairs = list(combinations(range(n), 2))
    four_count = 0
    for cuts in combinations(allcuts, 6):
        t = solve(matrix(cuts, pairs), [1] * 6)
        assert t is not None
        assert min(x for row in gamma(cuts, pairs, t, n) for x in row) >= 0
        four_count += 1
    assert four_count == 7

    # Exhaustive five-taxon singleton-plus-pair basis audit.
    n = 5
    pairs = list(combinations(range(n), 2))
    invertible = nonnegative = circular = 0
    for selected in combinations(pairs, 5):
        cuts = [{i} for i in range(n)] + [set(p) for p in selected]
        t = solve(matrix(cuts, pairs), [1] * 10)
        if t is None:
            continue
        invertible += 1
        ok = min(x for row in gamma(cuts, pairs, t, n) for x in row) >= 0
        degrees = [sum(i in p for p in selected) for i in range(n)]
        cycle = degrees == [2] * 5  # A simple 2-regular graph on 5 vertices is a 5-cycle.
        assert ok == cycle
        nonnegative += ok
        circular += cycle
    assert (invertible, nonnegative, circular) == (162, 12, 12)
    result = {
        "arithmetic": "exact integer/rational",
        "family_instances": family,
        "arbitrary_rhs_inverse_cases": inverse_cases,
        "four_taxon_bases": four_count,
        "five_taxon_invertible_bases_with_singletons": invertible,
        "five_taxon_nonnegative_bases_with_singletons": nonnegative,
        "five_taxon_full_circular_bases": circular,
        "lean_compiled": False,
    }
    print(json.dumps(result, indent=2))
    return result


if __name__ == "__main__":
    run()
