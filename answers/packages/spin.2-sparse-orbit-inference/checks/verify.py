#!/usr/bin/env python3
"""Exact checks of actual groups, orbit evidence, finite laws and DNA examples."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
import spin_sparse as spin

checks = Counter()


def check(test, category):
    assert test, category
    checks[category] += 1


for name, expected in [("JC", 24), ("K80", 8), ("K81", 4), ("SSM", 2)]:
    group = spin.GROUPS[name]
    check(len(group) == expected and spin.COMPLEMENT in group, "actual_groups")
    for g in group:
        for h in group:
            check(spin.compose(g, h) in group, "actual_groups")
    for n in range(1, 5):
        words = ["".join(x) for x in product(spin.DNA, repeat=n)]
        for x in words:
            orb = spin.orbit(x, group)
            check(x in orb and all(spin.orbit(y, group) == orb for y in orb), "orbit_partition")
        totals = Counter(spin.orbit(x, group)[0] for x in words)
        check(sum(totals.values()) == 4 ** n, "orbit_partition")

# Independent finite cylinders with history-dependent orbit probabilities.
# These are valid for the sequential evidence, not for conditioning on all
# future orbit labels in the separate iid Monte Carlo test.
alphabet = [(0, 0), (0, 1), (1, 0), (1, 1), (1, 2)]
for N in range(1, 7):
    expectation, hit_probability = F(0), F(0)
    for path in product(alphabet, repeat=N):
        counts, totals = Counter(), Counter()
        wealth, probability, hit = F(1), F(1), False
        for t, (i, j) in enumerate(path):
            # Deliberately depends on previously observed orientation.
            q0 = F(1, 4) if not t or path[t - 1][1] == 0 else F(3, 5)
            q = q0 if i == 0 else 1 - q0
            size = (2, 3)[i]
            probability *= q / size
            wealth *= F(size * (counts[i, j] + 1), totals[i] + size)
            counts[i, j] += 1
            totals[i] += 1
            hit |= wealth >= 2
        exact = F(1)
        for i, size in enumerate((2, 3)):
            numerator = size ** totals[i] * math.factorial(size - 1)
            for j in range(size):
                numerator *= math.factorial(counts[i, j])
            exact *= F(numerator, math.factorial(totals[i] + size - 1))
        check(wealth == exact, "adaptive_cylinder_closed_form")
        expectation += probability * wealth
        hit_probability += probability * hit
    check(expectation == 1, "adaptive_mean")
    check(hit_probability <= F(1, 2), "adaptive_stopping")

# Executable correspondence, using actual SPIn groups and DNA observations.
for model in spin.GROUPS:
    for path in product(["AA", "AC", "CG", "TT"], repeat=4):
        data = spin.summarize(path, model)
        batch = spin.evidence(data, exact=True)
        sequential = list(spin.stream_evidence_exact(path, model))[-1]
        check(batch == sequential, "executable_batch_stream")
        if len(data) == len(path):
            check(batch == 1, "singleton_blindness")
    separate = ["AAAA", "AAAC", "AACC", "ACGT"]
    data = spin.summarize(separate, model)
    check(len(data) == 4 and spin.evidence(data, True) == 1, "singleton_blindness")

# A genuine 64-taxon input, with no full pattern table allocated.
long_patterns = ["ACGT" * 16, "TGCA" * 16] * 12
for model in spin.GROUPS:
    data = spin.summarize(long_patterns, model)
    check(spin.evidence(data, True) == list(spin.stream_evidence_exact(long_patterns, model))[-1],
          "beyond_21_taxa")

# Exact iid Monte Carlo rank validity, including ties.
scores = [0, 0, 1]
for B in range(1, 5):
    size = len(scores) ** (B + 1)
    for k in range(B + 2):
        rejected = 0
        for draws in product(scores, repeat=B + 1):
            rank = sum(t >= draws[0] for t in draws)
            rejected += rank <= k
        check(F(rejected, size) <= F(k, B + 1), "exact_monte_carlo_ranks")

u = {"A": 1, "C": 1, "G": -1, "T": -1}
v = {"A": 1, "C": -1, "G": -1, "T": 1}
eta = F(2, 3)
for n in range(1, 6):
    words = ["".join(x) for x in product(spin.DNA, repeat=n)]
    base = F(1, 4 ** n)
    contrast = lambda x: u[x[0]] * math.prod(v[a] for a in x[1:])
    p = {x: base * (1 + eta * contrast(x)) for x in words}
    check(sum(p.values()) == 1 and min(p.values()) > 0, "positive_distribution")
    check(sum(abs(px - base) for px in p.values()) / 2 == eta / 2, "exact_tv")
    for x in words:
        y = "".join(spin.DNA[spin.COMPLEMENT[spin.DNA.index(a)]] for a in x)
        check(contrast(y) == -contrast(x), "complement_antisymmetry")
    for j in range(n):
        marginal = Counter()
        for x, px in p.items():
            marginal[x[:j] + x[j + 1:]] += px
        check(set(marginal.values()) == {F(1, 4 ** (n - 1))}, "all_deletion_marginals")
    # Unequal random orbit masses give different invariant competitors q.
    orbits = sorted({spin.orbit(x, spin.GROUPS["SSM"]) for x in words})
    for offset in (0, 1, 3):
        weights = [i + 1 + offset for i in range(len(orbits))]
        denom = sum(weights)
        q = {x: F(weights[i], 2 * denom) for i, orb in enumerate(orbits) for x in orb}
        check(sum(abs(p[x] - q[x]) for x in words) / 2 >= eta / 2, "tv_to_symmetric_competitors")

# Exact simple boundary and parser decisions.
demo = ROOT / "checks" / "example_64_taxa.fasta"
demo.write_text("".join(f">taxon_{i + 1}\n" + "".join(p[i] for p in long_patterns) + "\n"
                        for i in range(64)))
names, patterns = spin.read_fasta(demo)
check(len(names) == 64 and patterns == long_patterns, "fasta_transposition")
result = spin.analyze(patterns, ["SSM"], 19, 17, 0.05)
check(result["taxa"] == 64 and result["sites"] == 24, "full_cli_path")
biased = spin.analyze([long_patterns[0]] * 24, ["SSM"], 19, 17, 0.05)
check(biased["models"]["SSM"]["first_exact_threshold_crossing"] == 8,
      "exact_threshold_decision")

report = {"status": "passed", "arithmetic": "exact rational except diagnostic logarithms",
          "checks": dict(checks), "total_assertions": sum(checks.values()),
          "lean_compilation_by_this_check": "not run"}
print(json.dumps(report, indent=2))
(ROOT / "checks" / "results.json").write_text(json.dumps(report, indent=2) + "\n")
