#!/usr/bin/env python3
"""Exact checks; no Lean compiler is invoked."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import json
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from cycle_certificate import Table, check, dump_table, extracted, forward, load_table, residuals
from independent_coalescent import network_cf

C = Counter()


def verify_model(g, z, independent=False):
    T = forward(g, z)
    ans = check(T)
    assert ans["accepted"], ans
    gg = F(ans["gamma"])
    zz = list(map(F, ans["edge_survival"]))
    assert 0 < gg < 1 and all(0 < x <= 1 for x in zz)
    assert forward(gg, zz).rows == T.rows
    C["model_instances"] += 1
    C["raw_CF_coordinates"] += 3 * len(T.rows)
    C["polynomial_equations"] += sum(1 for _ in residuals(T))
    active = [i for i in range(1, len(z) - 1) if z[i] < 1]
    if active:
        assert gg == g and zz == list(z)
        L, R, ell, rho, gap = extracted(T)
        assert all(ell[i] / gap[i] == g for i in active)
        C["identifiable_instances"] += 1
    else:
        C["collapsed_instances"] += 1
        lo, hi = map(F, ans["gamma_open_interval"])
        for weight in [F(1, 7), F(1, 3), F(2, 3), F(6, 7)]:
            candidate = (1 - weight) * lo + weight * hi
            edges = [1 - lo / candidate] + [F(1)] * (len(z) - 2) + [1 - (1 - hi) / (1 - candidate)]
            assert forward(candidate, edges).rows == T.rows
            C["fiber_witnesses"] += 1
    assert all(sum(v) == 1 and all(x > 0 for x in v) for v in T.rows.values())
    if independent:
        for q, cf in T.rows.items():
            assert network_cf(g, list(z), q) == cf, (g, z, q, network_cf(g, list(z), q), cf)
            C["independent_coalescent_quartets"] += 1
    return T


grid = [F(1, 3), F(2, 3), F(1)]
for n in range(1, 4):
    for g in [F(1, 4), F(1, 2), F(3, 4)]:
        for z in product(grid, repeat=n + 2):
            verify_model(g, z, independent=(n <= 2))

rng = random.Random(20261130)
for n in [4, 5, 8, 12]:
    for sample in range(5):
        z = [F(rng.randrange(1, 10), 10) for _ in range(n + 2)]
        if sample == 0:
            z[1:-1] = [F(1)] * n
        if sample == 1:
            z[1:-2] = [F(1)] * (n - 1)  # the only usable pivot is the last internal edge
        verify_model(F(2, 5), z, independent=(n <= 5))

# A strictly positive normalized CF table satisfying every polynomial equation
# can still be outside the stochastic image. Its identified first edge is -1/5.
bad = forward(F(1, 2), [F(-1, 5), F(9, 10), F(9, 10)])
assert all(sum(v) == 1 and all(x > 0 for x in v) for v in bad.rows.values())
assert not any(x for _, x in residuals(bad))
assert not check(bad)["accepted"]
C["positive_algebraic_nonrealizable_examples"] += 1

# Exact single-row perturbations preserve normalization but violate the full
# model certificate; at least one unaffected anchor remains on these examples.
T = forward(F(2, 5), [F(2, 3)] * 6)
for q in T.rows:
    for shift in [F(1, 101), F(-1, 101)]:
        rows = dict(T.rows)
        a, b, c = rows[q]
        rows[q] = (a + shift, b - shift, c)
        altered = Table(T.labels, rows)
        assert not check(altered)["accepted"], q
        C["rejected_normalized_mutations"] += 1

# Invalid domains at isolated identifiable parameters.
for g, z in [(F(0), [F(1, 2)] * 3), (F(1), [F(1, 2)] * 3),
             (F(1, 2), [F(0), F(1, 2), F(1, 2)]),
             (F(1, 2), [F(1, 2), F(0), F(1, 2)]),
             (F(1, 2), [F(1, 2), F(3, 2), F(1, 2)])]:
    assert not check(forward(g, z))["accepted"]
    C["rejected_domain_boundaries"] += 1

# Input contract and roundtrip.
obj = dump_table(forward(F(2, 5), [F(1), F(3, 4), F(2, 3)]))
assert dump_table(load_table(obj)) == obj
for kind in ["missing", "duplicate", "float", "reordered"]:
    corrupt = json.loads(json.dumps(obj))
    if kind == "missing": corrupt["quartets"].pop()
    if kind == "duplicate": corrupt["quartets"].append(corrupt["quartets"][0])
    if kind == "float": corrupt["quartets"][0]["cf"][0] = 0.25
    if kind == "reordered": corrupt["quartets"][0]["taxa"].reverse()
    try:
        load_table(corrupt)
    except ValueError:
        C["input_rejections"] += 1
    else:
        raise AssertionError(kind)

(ROOT / "checks" / "example_8_cycle.json").write_text(json.dumps(dump_table(
    forward(F(2, 5), [F(4, 5), F(1), F(3, 4), F(1), F(2, 3), F(3, 5)])), indent=2) + "\n")
(ROOT / "checks" / "results.json").write_text(json.dumps(dict(C), indent=2) + "\n")
print(json.dumps(dict(C), indent=2))
