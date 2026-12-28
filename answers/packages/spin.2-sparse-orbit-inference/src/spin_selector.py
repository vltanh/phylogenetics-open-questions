#!/usr/bin/env python3
"""Calibrated smallest-symmetry selector for iid SPIn site patterns.

Observed-pattern sparsity is inherited from SPIn (2012). The added procedure
uses independent blocks, coordinate-pair medians and an explicit simultaneous
risk budget. All decisions and risk comparisons use integers/rational numbers.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import argparse
import json
import math

from spin_sparse import GROUPS, orbit, read_fasta


def majority_risk(blocks):
    if blocks < 1 or blocks % 2 == 0:
        raise ValueError("blocks must be a positive odd integer")
    r = blocks // 2
    return Fraction(math.comb(blocks, r + 1), 16 ** (r + 1))


def block_plan(sites, alpha=Fraction(1, 20), simultaneous=True):
    """One budget for all sample sizes: sum_L alpha/[L(L+1)] = alpha."""
    alpha = Fraction(str(alpha)) if not isinstance(alpha, Fraction) else alpha
    if sites < 1 or not 0 < alpha < 1:
        raise ValueError("positive sites and 0 < alpha < 1 are required")
    budget = alpha / (sites * (sites + 1)) if simultaneous else alpha
    blocks = 1
    while majority_risk(blocks) > budget:
        blocks += 2
    return {"blocks": blocks, "block_size": sites // blocks,
            "risk": majority_risk(blocks), "budget": budget,
            "sites_used": blocks * (sites // blocks)}


def robust_model_score(patterns, model, blocks, block_size):
    """Largest absolute median of within-orbit count differences."""
    r = blocks // 2
    groups = {}
    cache = {}
    for b in range(blocks):
        block = Counter(patterns[b * block_size:(b + 1) * block_size])
        for pattern, count in block.items():
            if pattern not in cache:
                members = orbit(pattern, GROUPS[model])
                cache[pattern] = members
            members = cache[pattern]
            key = members[0]
            if key not in groups:
                groups[key] = (members, [Counter() for _ in range(blocks)])
            groups[key][1][b][pattern] += count
    best = 0
    witness = None
    inspected = 0
    for members, counts in groups.values():
        # A majority of all-zero blocks forces every pair median to zero.
        if sum(bool(c) for c in counts) <= r:
            continue
        for left, right in combinations(members, 2):
            median = sorted(c[left] - c[right] for c in counts)[r]
            inspected += 1
            if abs(median) > best:
                best = abs(median)
                witness = [left, right]
    return {"maximum_absolute_median_count_difference": best,
            "rejected": best * best > 32 * block_size,
            "witness_pair": witness, "pair_comparisons": inspected,
            "occupied_orbits": len(groups)}


def select_symmetry(patterns, alpha=Fraction(1, 20), simultaneous=True):
    """Select the smallest nonrejected linear symmetry class, including GMM.

    On the simultaneous good event the selected class never exceeds the true
    smallest symmetry class. Equality additionally requires every smaller class
    to have some population within-orbit probability gap Delta with m*Delta^2>128.
    """
    plan = block_plan(len(patterns), alpha, simultaneous)
    result = {"sites": len(patterns), "taxa": len(patterns[0]),
              "scope": "iid full-pattern linear symmetry hierarchy only",
              "blocks": plan["blocks"], "block_size": plan["block_size"],
              "sites_used": plan["sites_used"],
              "risk_upper_bound": str(plan["risk"]),
              "risk_budget": str(plan["budget"]),
              "budget_scope": "all positive sample sizes" if simultaneous else "this sample size",
              "models": {}, "selected_symmetry_class": None}
    if plan["block_size"] == 0:
        result["status"] = "insufficient_sites_for_requested_risk_budget"
        return result
    for model in GROUPS:
        row = robust_model_score(patterns, model, plan["blocks"], plan["block_size"])
        result["models"][model] = row
        if result["selected_symmetry_class"] is None and not row["rejected"]:
            result["selected_symmetry_class"] = model
    if result["selected_symmetry_class"] is None:
        result["selected_symmetry_class"] = "GMM"
    result["status"] = "calibrated"
    result["sufficient_population_gap_squared_gt"] = str(Fraction(128, plan["block_size"]))
    result["decision_arithmetic"] = "exact integer: median_count_difference^2 > 32*block_size"
    result["interpretation"] = (
        "At the stated risk, no class more complex than the smallest true symmetry class is selected. "
        "Correct selection is guaranteed when every smaller class exceeds the stated squared-gap condition. "
        "No claim about stochastic phylogenetic mixture membership follows.")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fasta")
    parser.add_argument("--alpha", default="0.05")
    parser.add_argument("--fixed-sample", action="store_true",
                        help="spend alpha at this one sample size; default covers all sample sizes")
    args = parser.parse_args()
    _, patterns = read_fasta(args.fasta)
    print(json.dumps(select_symmetry(patterns, Fraction(args.alpha), not args.fixed_sample), indent=2))


if __name__ == "__main__":
    main()
