#!/usr/bin/env python3
"""Independent exact checks of the finite statements and recursive implementation.
No stochastic simulation or Lean invocation is used.
"""
from __future__ import annotations
from collections import defaultdict
from fractions import Fraction as F
from itertools import product, combinations
import json
from pathlib import Path
from evidence import Evidence, PAIRS, pair_capital, cut_evidence, ebh

COUNTS = defaultdict(int)


def weighted_average(outcomes, probabilities, function):
    return sum((p * function(x) for x, p in zip(outcomes, probabilities)), F(0))


def recursive_check(outcomes, probabilities, depth, schedule, stop, nulls, alpha):
    """Expand a joint whole-locus law. Coordinates can be perfectly dependent."""
    names = [f"q{i}" for i in range(len(outcomes[0]))]
    totals = {"fdr": F(0), "e": [F(0)] * len(names), "prob": F(0)}

    def visit(history, mass):
        state = Evidence(names)
        for t, outcome in enumerate(history):
            selected = schedule(history[:t])
            state.observe({names[i]: outcome[i] for i in selected})
        values = state.values()
        selected = ebh(values, alpha)
        if len(history) == depth or stop(history, selected):
            totals["prob"] += mass
            totals["fdr"] += mass * F(sum(names[i] in selected for i in nulls),
                                      max(1, len(selected)))
            for i, q in enumerate(names):
                totals["e"][i] += mass * values[q]
            return
        for outcome, p in zip(outcomes, probabilities):
            if p:
                visit(history + (outcome,), mass * p)

    visit((), F(1))
    assert totals["prob"] == 1
    assert totals["fdr"] <= alpha * F(len(nulls), len(names))
    assert all(totals["e"][i] <= 1 for i in nulls)
    COUNTS["exact_joint_stopping_laws"] += 1
    return totals


# Closed form independently versus every short sequence and every sparse schedule.
for length in range(8):
    for seq in product(range(3), repeat=length):
        state = Evidence(["q"])
        n = [0, 0, 0]
        for t, z in enumerate(seq):
            use = t == 0 or seq[t - 1] != 2   # predictable, not based on z
            state.observe({"q": z} if use else {})
            if use:
                n[z] += 1
            assert state.capitals["q"] == [pair_capital(n[i], n[j]) for i, j in PAIRS]
            assert state.values()["q"] == cut_evidence(n)
        COUNTS["predictable_count_paths"] += 1

# Arbitrary dependence across two quartet coordinates, including a perfectly shared locus.
laws = [
    ([(0, 0), (1, 1), (2, 2)], [F(1, 3)] * 3, [0, 1]),
    ([(0, 0), (1, 2), (2, 1)], [F(3, 5), F(1, 5), F(1, 5)], [0, 1]),
    ([(0, 0), (0, 1), (1, 2), (2, 2)], [F(1, 2), F(1, 6), F(1, 6), F(1, 6)], [0]),
    ([(0, 0), (0, 1), (1, 2), (2, 2)], [F(1, 10), F(1, 10), F(2, 5), F(2, 5)], [0]),
]
schedules = [lambda h: [0, 1],
             lambda h: [0] if h and h[-1][0] == 0 else [0, 1],
             lambda h: [len(h) % 2]]
stops = [lambda h, r: False,
         lambda h, r: bool(r),
         lambda h, r: len(h) >= 2 and h[-1][0] == h[-2][0]]
for outcomes, ps, nulls in laws:
    for sched in schedules:
        for stop in stops:
            for alpha in [F(1, 10), F(1, 2), F(9, 10)]:
                recursive_check(outcomes, ps, 5, sched, stop, nulls, alpha)

# Deep exact null calculations by count-state dynamic programming. These really reject.
# Two quartet coordinates are perfectly dependent: their joint observations coincide.
for alpha in [F(1, 10), F(1, 2), F(9, 10)]:
    for threshold in [1 / alpha, 2 / alpha]:
        active = {(0, 0): F(1)}
        hit = F(0)
        stopped_e = F(0)
        for t in range(61):
            nxt = defaultdict(F)
            for (a, b), prob in active.items():
                e = cut_evidence([a, b, 0])
                if e >= threshold:
                    hit += prob
                    stopped_e += prob * e
                elif t == 60:
                    stopped_e += prob * e
                else:
                    nxt[(a + 1, b)] += prob / 2
                    nxt[(a, b + 1)] += prob / 2
            active = nxt
        assert 0 < hit <= 1 / threshold
        assert stopped_e <= 1
        COUNTS["nontrivial_exact_crossing_laws"] += 1

# Exhaustive deterministic self-consistency and e-BH for finite grids.
for m in range(1, 5):
    names = [str(i) for i in range(m)]
    for vals in product([F(0), F(1, 2), F(1), F(2), F(4), F(10)], repeat=m):
        es = dict(zip(names, vals))
        for alpha in [F(1, 10), F(1, 2), F(9, 10)]:
            selected = ebh(es, alpha)
            assert all(F(m) <= alpha * len(selected) * es[q] for q in selected)
            for mask in range(1 << m):
                nulls = {names[i] for i in range(m) if mask >> i & 1}
                lhs = F(len(nulls.intersection(selected)), max(1, len(selected)))
                rhs = alpha / m * sum((es[q] for q in nulls), F(0))
                assert lhs <= rhs
                COUNTS["fdp_certificates"] += 1

# One-locus universal null contains each Dirac law: exact algebraic obstruction.
for g in product([F(0), F(1, 2), F(1), F(3, 2), F(2)], repeat=3):
    all_nulls = []
    for denom in range(1, 13):
        for a in range(denom + 1):
            for b in range(denom - a + 1):
                p = [F(a, denom), F(b, denom), F(denom - a - b, denom)]
                if any(p[i] == p[j] for i, j in PAIRS):
                    all_nulls.append(p)
    admissible = all(sum(x * y for x, y in zip(p, g)) <= 1 for p in all_nulls)
    assert admissible == all(x <= 1 for x in g)
    COUNTS["one_locus_obstruction_cases"] += 1

# Illegal within-locus selection: a symmetric pair is selected only on plus outcomes.
for b in [F(1, 8), F(1, 4), F(1, 2), F(1)]:
    assert F(1, 2) * (1 + b) + F(1, 2) > 1
    COUNTS["selection_counterexamples"] += 1

# Realized non-null data can yield useful, finite decisions with the exact implementation.
state = Evidence(["signal", "balanced"])
for z in [0] * 180 + [1] * 60 + [2] * 12:
    t = state.loci
    state.observe({"signal": z, "balanced": t % 3})
r = state.report(F(1, 20), F(1, 20))
assert r["e_bh_noncut_quartets"] == ["signal"]
assert r["fwer_crossings"] == ["signal"]
COUNTS["nontrivial_cli_case"] = 1

print(json.dumps(dict(COUNTS), indent=2, sort_keys=True))
