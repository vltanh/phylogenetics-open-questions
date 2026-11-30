#!/usr/bin/env python3
"""Independent finite-location, uniformization, epoch, and image audits.

All structural assertions use exact rational arithmetic. The optional SciPy
matrix-exponential audit is explicitly numerical and reported separately.
No Lean build or kernel check is performed by this script.
"""

from __future__ import annotations

from fractions import Fraction as F
from itertools import combinations, permutations, product
from pathlib import Path
import json
import math
import random

PAIRS = ((0, 1), (0, 2), (1, 2))
COUNTS = {}


def occupancy(loc):
    if len(set(loc)) == 1:
        return 0
    for i, (a, b) in enumerate(PAIRS):
        if loc[a] == loc[b]:
            return i + 1
    return 4


def generator(d, c, m):
    """Five transient states and three absorbing topology states."""
    q = [[F(0) for _ in range(8)] for _ in range(8)]
    for i in range(3):
        q[0][i + 1] = (d - 1) * m
        q[0][i + 5] = c
        q[i + 1][0] = m
        for j in range(3):
            if j != i:
                q[i + 1][j + 1] = m
        q[i + 1][4] = 2 * (d - 2) * m
        q[i + 1][i + 5] = c
        q[4][i + 1] = 2 * m
    for i in range(5):
        q[i][i] = -sum(q[i])
    return q


def location_audit():
    nrows = ncontrasts = 0
    for d in range(2, 8):
        for c, m in product((F(0), F(1, 3), F(1), F(2)), (F(0), F(1, 7), F(1, 2))):
            q = generator(d, c, m)
            rate = c + 2 * d * m
            for loc in product(range(d), repeat=3):
                row = [F(0)] * 8
                state = occupancy(loc)
                # Build a row from individual labelled-lineage migration events.
                for lineage in range(3):
                    for target in range(d):
                        if target == loc[lineage]:
                            continue
                        next_loc = list(loc)
                        next_loc[lineage] = target
                        row[occupancy(next_loc)] += m
                        row[state] -= m
                for i, (a, b) in enumerate(PAIRS):
                    if loc[a] == loc[b]:
                        row[i + 5] += c
                        row[state] -= c
                assert row == q[state], (d, c, m, loc, row, q[state])
                nrows += 1
                for i, j in combinations(range(3), 2):
                    g = [F(0)] * 8
                    g[i + 1], g[j + 1] = F(1), F(-1)
                    assert sum(row[k] * g[k] for k in range(8)) == -rate * g[state]
                    reward = row[i + 5] - row[j + 5]
                    assert reward == c * g[state]
                    ncontrasts += 1
    COUNTS["full_location_generator_rows"] = nrows
    COUNTS["full_location_contrasts"] = ncontrasts


def multiply(v, p):
    return [sum(v[i] * p[i][j] for i in range(len(v))) for j in range(len(v))]


def uniformization_audit():
    n = 0
    for d in range(2, 7):
        for c, m in product((F(1, 3), F(1), F(2)), (F(0), F(1, 7), F(1, 2))):
            q = generator(d, c, m)
            scale = 1 + max(-q[i][i] for i in range(5)) + c + 2 * d * m
            p = [[F(i == j) + q[i][j] / scale for j in range(8)] for i in range(8)]
            assert all(min(row) >= 0 and sum(row) == 1 for row in p)
            decay = 1 - (c + 2 * d * m) / scale
            ratio = c / (c + 2 * d * m)
            for initial in range(5):
                if d == 2 and initial == 4:
                    continue
                v = [F(i == initial) for i in range(8)]
                for step in range(13):
                    b = ratio * (1 - decay ** step)
                    win = [v[i + 5] + sum(v[:5]) / 3 for i in range(3)]
                    w = [F(initial == i + 1) for i in range(3)]
                    target = [F(1, 3) + b * (wi - sum(w) / 3) for wi in w]
                    assert win == target, (d, c, m, initial, step)
                    n += 1
                    v = multiply(v, p)
    COUNTS["exact_uniformization_laws"] = n


def bias(es):
    result, attenuation = F(0), F(1)
    for e, r in es:
        result += attenuation * r * (1 - e)
        attenuation *= e
    return result


def epoch_audit():
    values = list(product((F(0), F(1, 4), F(1, 2), F(1)), repeat=2))
    words = list(product(values, repeat=3))
    rng = random.Random(20261129)
    words += [tuple(rng.choice(values) for _ in range(6)) for _ in range(12)]
    nperm = nswap = 0
    for word in words:
        low = bias(sorted(word, key=lambda x: x[1]))
        high = bias(sorted(word, key=lambda x: -x[1]))
        assert 0 <= low <= high <= 1
        for perm in set(permutations(word)):
            assert low <= bias(perm) <= high
            nperm += 1
        for i in range(len(word) - 1):
            a, b = word[i:i+2]
            swapped = word[:i] + (b, a) + word[i+2:]
            prefix = math.prod(e for e, _ in word[:i])
            assert bias(word) - bias(swapped) == prefix * (1-a[0]) * (1-b[0]) * (a[1]-b[1])
            nswap += 1
    COUNTS["epoch_orders"] = nperm
    COUNTS["epoch_adjacent_swaps"] = nswap


def observed(truth, s, b, w):
    return [F(i == truth) * (1 - s) + s * (F(1, 3) + b * (w[i] - sum(w)/3)) for i in range(3)]


def attainable(truth, s, b, q):
    floor = s * (1-b) / 3
    if s*b == 0:
        return q == observed(truth, s, b, [F(0)] * 3)
    weights = [(q[i] - floor - F(i == truth)*(1-s))/(s*b) for i in range(3)]
    return min(weights) >= 0 and sum(weights) == 1


def geometry_audit():
    nlaw = noverlap = ndecision = 0
    weights = [[F(a, 4), F(b, 4), F(c, 4)] for a, b, c in product(range(5), repeat=3) if a+b+c <= 4]
    for s, b in product((F(0), F(1, 4), F(1, 2), F(2, 3), F(4, 5), F(1)), repeat=2):
        for truth in range(3):
            for w in weights:
                q = observed(truth, s, b, w)
                assert min(q) >= 0 and sum(q) == 1
                v = [wi+(1-sum(w))/3 for wi in w]
                assert min(v) >= 0 and sum(v) == 1
                assert q == observed(truth, s, b, v)
                assert attainable(truth, s, b, q)
                for other in range(3):
                    if other != truth:
                        assert q[truth]-q[other] >= 1-s*(1+b)
                nlaw += 1
            for other in range(3):
                if other == truth:
                    continue
                q = observed(truth, s, b, [F(i==other) for i in range(3)])
                assert q[truth]-q[other] == 1-s*(1+b)
        # Explicit equality-law witnesses are tested including all degenerate
        # s*b=0 endpoints. The coordinate lower bounds independently certify
        # that the opposite inequalities make an intersection impossible.
        floor = s*(1-b)/3
        pair_q = [floor+(1-s+s*b)/2, floor+(1-s+s*b)/2, floor]
        pair_exists = attainable(0, s, b, pair_q) and attainable(1, s, b, pair_q)
        assert pair_exists == (s*(1+b) >= 1)
        triple_q = [F(1, 3)]*3
        triple_exists = all(attainable(i, s, b, triple_q) for i in range(3))
        assert triple_exists == (s*(2+b) >= 2)
        noverlap += 2
    for a in range(51):
        for b in range(51-a):
            decision = [F(a,50), F(b,50), F(50-a-b,50)]
            errors = [1-p for p in decision]
            assert max(errors[:2]) >= F(1,2)
            assert max(errors) >= F(2,3)
            ndecision += 1
    COUNTS["rational_topology_laws"] = nlaw
    COUNTS["pair_triple_overlap_cases"] = noverlap
    COUNTS["randomized_decision_vectors"] = ndecision


def exponential_audit():
    try:
        import numpy as np
        from scipy.linalg import expm
    except ImportError:
        COUNTS["numerical_matrix_exponentials"] = "not run: SciPy unavailable"
        return
    n = 0
    for d in range(2, 9):
        for params in ((1., .1, .2), (.4, .8, 2.), (2., 0., 1.), (.1, 2., 10.)):
            c, m, t = params
            q = np.array(generator(d,c,m), dtype=float)
            transition = expm(q*t)
            b = c/(c+2*d*m) * (1-math.exp(-(c+2*d*m)*t))
            for start in range(5 if d>2 else 4):
                win = transition[start,5:]+sum(transition[start,:5])/3
                w = np.array([float(start==i+1) for i in range(3)])
                assert np.max(np.abs(win-(1/3+b*(w-sum(w)/3)))) < 2e-12
                n += 1
    COUNTS["numerical_matrix_exponential_laws"] = n


def main():
    location_audit()
    uniformization_audit()
    epoch_audit()
    geometry_audit()
    exponential_audit()
    result = {"result": "PASS", "lean_compiled": False, "counts": COUNTS}
    print(json.dumps(result, indent=2, sort_keys=True))
    Path(__file__).with_name("verification.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")


if __name__ == "__main__":
    main()
