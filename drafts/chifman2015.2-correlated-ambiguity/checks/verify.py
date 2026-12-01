#!/usr/bin/env python3
"""Independent exact checks; optional NumPy checks are explicitly numerical."""
from __future__ import annotations

import itertools
import json
import random
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

from correct_designs import apply_product, correct, inverse

counts = Counter()
rng = random.Random(20261129)


def mm(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def eye(k):
    return [[F(i == j) for j in range(k)] for i in range(k)]


def rank(a):
    a = [row[:] for row in a]
    piv = 0
    for j in range(len(a[0])):
        i = next((i for i in range(piv, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[piv], a[i] = a[i], a[piv]
        scale = a[piv][j]
        a[piv] = [z/scale for z in a[piv]]
        for i in range(piv+1, len(a)):
            scale = a[i][j]
            a[i] = [x-scale*y for x, y in zip(a[i], a[piv])]
        piv += 1
        if piv == len(a):
            break
    return piv


def kron(a, b):
    return [[a[i][j]*b[h][l] for j in range(len(a)) for l in range(len(b))]
            for i in range(len(a)) for h in range(len(b))]


def M(k, seed):
    # Directly split the mass of the observed set {latent, seed}.
    out = [[F(0) for _ in range(k)] for _ in range(k)]
    for latent in range(k):
        code = {latent, seed}
        for observed in code:
            out[observed][latent] = F(1, len(code))
    return out


def pooled(p, k):
    out = {x: F(0) for x in p}
    for u, v in itertools.product(range(k), repeat=2):
        q = apply_product(p, [M(k, s) for s in [u, v, u, v]], k)
        for x in p:
            out[x] += q[x]/k**2
    return out


def flatten(p, k, split):
    order = [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 2, 1)][split]
    pairs = list(itertools.product(range(k), repeat=2))
    a = []
    for row in pairs:
        line = []
        for col in pairs:
            x = [0]*4
            for i, state in zip(order, row+col):
                x[i] = state
            line.append(p[tuple(x)])
        a.append(line)
    return a


def l1(p, q):
    return sum(abs(p[x]-q[x]) for x in p)


def run():
    numeric = []
    for k in range(2, 7):
        pats = list(itertools.product(range(k), repeat=4))
        u = {x: F(1, k**4) for x in pats}
        h = [[F(k*(i == j)+3, 4*k*k) for j in range(k)] for i in range(k)]
        d = [[F(4*k*(i == j)-3) for j in range(k)] for i in range(k)]
        L = k*k*(16*k-15)
        assert mm(h, d) == eye(k) == mm(d, h)
        assert sum(z*z for row in kron(d, d) for z in row) == L*L
        counts["pair_inverse_and_norm"] += 3
        for seed in range(k):
            n = [[F(2*(i == j)-(i == seed)) for j in range(k)] for i in range(k)]
            assert inverse(M(k, seed)) == n
            assert mm(n, M(k, seed)) == eye(k)
            counts["leaf_inverse"] += 2
            for state in range(k):
                soft = [F(y in {seed,state}, len({seed,state})) for y in range(k)]
                result = [sum(n[y][z]*soft[z] for z in range(k)) for y in range(k)]
                assert result == [F(y == state) for y in range(k)]
                counts["pointwise_recovery"] += 1
        q = pooled(u, k)
        expected = {x: h[x[0]][x[2]]*h[x[1]][x[3]] for x in pats}
        assert q == expected and sum(q.values()) == 1 and min(q.values()) > 0
        counts["exact_pooled_entries"] += len(pats)
        assert rank(flatten(q, k, 0)) == k*k
        assert rank(flatten(q, k, 1)) == 1
        assert rank(flatten(q, k, 2)) == k*k
        counts["flattening_ranks"] += 3
        for trial in range(3):
            weights = [rng.randrange(1, 20) for _ in pats]
            total = sum(weights)
            p = dict(zip(pats, [F(z,total) for z in weights]))
            eta = F(1, 32*L)
            jc = [[eta*(i == j)+(1-eta)/k for j in range(k)] for i in range(k)]
            p_eta = apply_product(p, [jc]*4, k)
            q_eta = pooled(p_eta, k)
            assert sum(p_eta.values()) == 1 and min(p_eta.values()) > 0
            assert l1(p_eta, u) <= 2*(1-(1-eta)**4) <= 8*eta < F(1, 2*L)
            assert l1(q_eta, q) <= l1(p_eta, u)
            counts["terminal_and_contraction_instances"] += 1
            try:
                import numpy as np
            except ImportError:
                np = None
            if np is not None:
                r = k*(k+1)//2
                scores = [float(np.linalg.norm(np.linalg.svd(
                    np.array([[float(z) for z in row] for row in flatten(q_eta,k,s)]),
                    compute_uv=False)[r:])) for s in range(3)]
                assert scores[1] < scores[0] and scores[1] < scores[2]
                numeric.append({"k": k, "rank": r, "trial": trial, "scores": scores})
        # Exact end-to-end CLI input, using two recorded correlated designs.
        p = {x: F((1+sum(x))**2) for x in pats}
        total = sum(p.values()); p = {x: mass/total for x,mass in p.items()}
        channels = {}; strata = []
        for name, seeds in [("a", [0,1,0,1]), ("b", [1,0,1,0])]:
            mats = [M(k, seed) for seed in seeds]
            qd = apply_product(p, mats, k)
            channels[name] = [[[str(z) for z in row] for row in mat] for mat in mats]
            strata.append({"design": name, "weight": "1/2", "l1_error_bound": "1/1000",
                           "frequencies": [{"pattern": list(x), "mass": str(mass)}
                                           for x,mass in qd.items()]})
        request = {"alphabet": list(range(k)), "channels": channels, "strata": strata}
        result = correct(request)
        recovered = {tuple(item["pattern"]): F(item["mass"])
                     for item in result["corrected_frequencies"]}
        assert recovered == p and F(result["mass"]) == 1
        assert F(result["deterministic_l1_error_bound"]) == F(81,1000)
        counts["exact_cli_instances"] += 1
        if k == 2:
            Path(__file__).with_name("example.json").write_text(json.dumps(request, indent=2)+"\n")
    report = {"status": "passed", "exact_checks": dict(counts),
              "numeric_svd_checks": numeric,
              "note": "Exact finite checks support the general proof; they do not replace it. This numerical script does not execute Lean; current build and kernel evidence is recorded in docs/AUDIT.md."}
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    run()
