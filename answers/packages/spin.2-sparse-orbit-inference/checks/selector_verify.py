#!/usr/bin/env python3
"""Exact checks for the iid smallest-symmetry selector; no Lean compilation."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
import spin_sparse as sparse
import spin_selector as selector

checks = Counter()


def check(statement, category):
    assert statement, category
    checks[category] += 1


# Actual finite product laws, including zero probability atoms.
for p in [(F(1, 2), F(1, 2)), (F(1, 3), F(2, 3)),
          (F(1, 4), F(1, 4), F(1, 2)), (F(0), F(1))]:
    for m in range(1, 6):
        expected_loss = F(0)
        mass = F(0)
        for path in product(range(len(p)), repeat=m):
            probability = math.prod(p[a] for a in path)
            freq = [F(path.count(a), m) for a in range(len(p))]
            loss = sum((freq[a] - p[a]) ** 2 for a in range(len(p)))
            mass += probability
            expected_loss += probability * loss
            for a, b in combinations(range(len(p)), 2):
                error = (freq[a] - freq[b]) - (p[a] - p[b])
                check(error ** 2 <= 2 * loss, "pair_error_control")
        check(mass == 1, "iid_mass")
        check(expected_loss == (1 - sum(x*x for x in p)) / m,
              "exact_empirical_second_moment")

# Exact binomial count probabilities are a compressed exhaustive binary law.
# The chosen calibrated radii are rational, so every comparison stays exact.
for p in [F(1, 10), F(1, 3), F(1, 2), F(9, 10)]:
    for m, epsilon in [(32, F(1)), (128, F(1, 2)), (512, F(1, 4))]:
        risk = F(0)
        for count in range(m + 1):
            if abs(2 * (F(count, m) - p)) > epsilon:
                risk += math.comb(m, count) * p**count * (1 - p)**(m-count)
        check(risk <= F(1, 16), "calibrated_block_failure")

# Enumerate actual independent block failure bits; compare to the subset bound.
for bad_mass in [F(0), F(1, 64), F(1, 16)]:
    for blocks in [1, 3, 5, 7, 9]:
        r = blocks // 2
        risk = sum((bad_mass ** sum(bits) * (1 - bad_mass) ** (blocks - sum(bits))
                    for bits in product((0, 1), repeat=blocks) if sum(bits) >= r + 1), F(0))
        check(risk <= selector.majority_risk(blocks), "actual_majority_law")
        check(selector.majority_risk(blocks) <= F(1, 16 * 4**r), "geometric_majority_bound")

# Every possible length-five scalar sample from five values: median rank
# definition and the deterministic majority accuracy implication.
for values in product([-2, -1, 0, 1, 2], repeat=5):
    median = sorted(values)[2]
    check(sum(v < median for v in values) <= 2 and sum(median < v for v in values) <= 2,
          "median_rank_definition")
    if sum(abs(v) > 1 for v in values) <= 2:
        check(abs(median) <= 1, "median_majority_accuracy")

# Integer threshold equivalence and all-L rational risk scheduling.
for m in [1, 8, 32, 128, 512, 4096]:
    for d in range(m + 1):
        check((d*d > 32*m) == (F(d, m)**2 > F(32, m)), "integer_threshold")
budget_sum = F(0)
for sites in list(range(1, 301)) + [1000, 10000, 100000, 1000000]:
    plan = selector.block_plan(sites, F(1, 20), True)
    check(plan["risk"] <= plan["budget"], "scheduled_risk")
    check(plan["sites_used"] <= sites, "sites_budget")
    if sites <= 300:
        budget_sum += plan["budget"]
check(budget_sum == F(1, 20) * (1 - F(1, 301)), "telescoping_error_budget")

# Balanced deterministic samples from a group orbit have that population's
# within-block frequencies exactly. A pattern containing all four bases has
# trivial stabilizer, so these examples realize every strict hierarchy level.
base = "ACGT" * 16
hierarchy_results = {}
for true_model in ["JC", "K80", "K81", "SSM", "GMM"]:
    members = sparse.orbit(base, sparse.GROUPS[true_model]) if true_model != "GMM" else (base,)
    m, blocks = 24576, 3
    block = list(members) * (m // len(members))
    patterns = block * blocks
    result = selector.select_symmetry(patterns, F(1, 20), simultaneous=False)
    check(result["blocks"] == blocks and result["block_size"] == m, "hierarchy_plan")
    check(result["selected_symmetry_class"] == true_model, "all_hierarchy_levels_64_taxa")
    check(result["taxa"] == 64, "all_hierarchy_levels_64_taxa")
    hierarchy_results[true_model] = result

# Sparse optimization has exactly the dense all-pairs median result for every
# five-site path over four patterns, under every actual group.
patterns4 = ["AA", "AC", "GT", "TT"]
for path in product(patterns4, repeat=5):
    # Unequal remainder is intentionally ignored (first 3 of 5 sites).
    for model, group in sparse.GROUPS.items():
        got = selector.robust_model_score(path, model, 3, 1)
        all_words = ["".join(x) for x in product(sparse.DNA, repeat=2)]
        best = 0
        for a, b in combinations(all_words, 2):
            if b not in sparse.orbit(a, group):
                continue
            median = sorted(int(path[i] == a) - int(path[i] == b) for i in range(3))[1]
            best = max(best, abs(median))
        check(got["maximum_absolute_median_count_difference"] == best,
              "sparse_dense_selector_correspondence")

result = {"status": "passed", "total_assertions": sum(checks.values()),
          "categories": dict(checks),
          "hierarchy_examples": {name: {"taxa": row["taxa"], "sites": row["sites"],
             "selected": row["selected_symmetry_class"], "risk": row["risk_upper_bound"],
             "block_size": row["block_size"]} for name, row in hierarchy_results.items()},
          "note": "Exact arithmetic and finite enumerations; this numerical script does not compile Lean or measure empirical performance."}
(ROOT / "checks/selector-results.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
