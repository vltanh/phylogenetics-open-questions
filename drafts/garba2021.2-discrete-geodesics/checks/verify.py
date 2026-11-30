#!/usr/bin/env python3
"""Independent exact channel checks and numerical path cross-checks.

The numerical checks never stand in for the all-partition source proof.
"""
from fractions import Fraction as Q
from pathlib import Path
import json
import math
import random
import numpy as np
from regularize import regularize as butterfly_regularize

ROOT = Path(__file__).resolve().parents[1]
rng = random.Random(20261129)
counts = {"exact_scalar_compositions": 0, "exact_product_rows": 0,
          "exact_leaf_laws": 0, "exact_cfn_quartets": 0,
          "numerical_channel_checks": 0, "numerical_angle_checks": 0,
          "numerical_partition_certificates": 0}

def bit(u, a, b):
    return 1-u if a == b else u

def matrix(n, rates):
    return [[math.prod(bit(rates[i], (x >> i) & 1, (y >> i) & 1)
                       for i in range(n)) for y in range(1 << n)]
            for x in range(1 << n)]

def push(p, K):
    return [sum(p[x] * K[x][y] for x in range(len(p))) for y in range(len(K[0]))]

def hellinger(p, q):
    return float(np.linalg.norm(np.sqrt(np.array(p, dtype=float)) -
                                np.sqrt(np.array(q, dtype=float))))

grid = [Q(i, 16) for i in range(9)]
for u in grid:
    for v in grid:
        w = u + v - 2*u*v
        assert 0 <= w <= Q(1, 2)
        for a in (0, 1):
            for b in (0, 1):
                assert sum(bit(u, a, z) * bit(v, z, b) for z in (0, 1)) == bit(w, a, b)
                counts["exact_scalar_compositions"] += 1

for n in range(5):
    for _ in range(8):
        u = [rng.choice(grid) for _ in range(n)]
        v = rng.choice(grid)
        K, J = matrix(n, u), matrix(n, [v]*n)
        for row in K + J:
            assert all(k >= 0 for k in row) and sum(row) == 1
            counts["exact_product_rows"] += 1
        raw = [Q(rng.randrange(6)) for _ in range(1 << n)]
        if not sum(raw):
            raw[0] = Q(1)
        total = sum(raw)
        p = [x/total for x in raw]
        w = [x + v - 2*x*v for x in u]
        assert push(push(p, K), J) == push(p, matrix(n, w))
        assert min(push(p, J)) >= v**n
        assert butterfly_regularize(p, v) == push(p, J)
        counts["exact_leaf_laws"] += 1

def quartet(u, internal):
    """Direct ancestral-state enumeration, independent of the leaf matrix code."""
    p = []
    for y in range(16):
        value = Q(0)
        for a in (0, 1):
            for b in (0, 1):
                term = Q(1, 2) * bit(internal, a, b)
                for i, parent in enumerate([a, a, b, b]):
                    term *= bit(u[i], parent, (y >> i) & 1)
                value += term
        p.append(value)
    return p

for _ in range(48):
    u = [rng.choice(grid) for _ in range(4)]
    v, internal = rng.choice(grid), rng.choice(grid)
    old = quartet(u, internal)
    new = quartet([x + v - 2*x*v for x in u], internal)
    assert push(old, matrix(4, [v]*4)) == new
    assert min(new) >= v**4
    counts["exact_cfn_quartets"] += 1

for n in range(8):
    for _ in range(12):
        raw = np.array([rng.randrange(8) for _ in range(1 << n)], dtype=float)
        raw[0] += 1
        p = raw/raw.sum()
        rawq = np.array([rng.randrange(8) for _ in range(1 << n)], dtype=float)
        rawq[0] += 1
        q = rawq/rawq.sum()
        s, t = rng.random()*math.pi/4, rng.random()*math.pi/4
        K = np.array(matrix(n, [math.sin(s)**2]*n), dtype=float)
        J = np.array(matrix(n, [math.sin(t)**2]*n), dtype=float)
        ps, pt, qs = p@K, p@J, q@K
        assert hellinger(ps, qs) <= hellinger(p, q) + 2e-12
        assert min(ps) >= math.sin(s)**(2*n) - 2e-12
        counts["numerical_channel_checks"] += 1
        assert hellinger(ps, pt) <= math.sqrt(n)*abs(s-t) + 2e-12
        row_h2 = hellinger(K[0], J[0])**2
        assert abs(row_h2 - (2 - 2*math.cos(s-t)**n)) <= 1e-11
        counts["numerical_angle_checks"] += 1

def star(n, angles):
    p = np.zeros(1 << n)
    p[0] += 0.5
    p[-1] += 0.5
    K = np.array(matrix(n, [math.sin(x)**2 for x in angles]), dtype=float)
    return p@K

for n in range(2, 7):
    s = 0.11
    K = np.array(matrix(n, [math.sin(s)**2]*n), dtype=float)
    fixed = [0.17 + 0.015*i for i in range(n)]
    def path(t):
        # This CFN star path passes through the all-coincident law at t=1/2.
        return star(n, [a*abs(2*t-1) for a in fixed])
    p, q = path(0), path(1)
    assert min(path(0.5)) == 0
    for _ in range(15):
        times = [0.0, 0.5, 1.0] + [rng.random() for _ in range(20)]
        times = sorted(set(times))
        raw_length = middle_length = left_length = right_length = 0.0
        for a, b in zip(times, times[1:]):
            raw_length += hellinger(path(a), path(b))
            middle_length += hellinger(path(a)@K, path(b)@K)
            Ka = np.array(matrix(n, [math.sin(s*a)**2]*n))
            Kb = np.array(matrix(n, [math.sin(s*b)**2]*n))
            left_length += hellinger(p@Ka, p@Kb)
            Ka = np.array(matrix(n, [math.sin(s*(1-a))**2]*n))
            Kb = np.array(matrix(n, [math.sin(s*(1-b))**2]*n))
            right_length += hellinger(q@Ka, q@Kb)
        assert middle_length <= raw_length + 1e-11
        assert max(left_length, right_length) <= math.sqrt(n)*s + 1e-11
        assert left_length + middle_length + right_length <= raw_length + 2*math.sqrt(n)*s + 1e-11
        counts["numerical_partition_certificates"] += 1

report = {"status": "passed", "seed": 20261129, "counts": counts,
          "scope": "Exact rational checks and floating-point cross-checks only; no Lean execution.",
          "maximum_n_exact": 4, "maximum_n_numerical": 7,
          "formal_claim": "All N; the finite runs are not the proof."}
(ROOT / "checks" / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2))
