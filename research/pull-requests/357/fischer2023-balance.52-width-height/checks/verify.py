#!/usr/bin/env python3
"""Check the implementation against independently enumerated level profiles.

independent_profiles.py was written by the coordinating agent before the
implementation existed. It enumerates every binary level profile with <=20
leaves directly from feasible numbers of internal vertices at successive levels.
"""
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import json
import runpy

from solver import construct, fixed_height_optimum, level_cost, ratio_optimum, stats


def main() -> None:
    independent = runpy.run_path(str(Path(__file__).with_name("independent_profiles.py")))
    realized = independent["realized"]
    fixed = defaultdict(int)
    witness_checks = 0
    for n, h, d, j in sorted(realized):
        fixed[n, h] = max(fixed[n, h], 2*j)
        tree = construct(n, h, d, 2*j)
        size, height, profile = stats(tree)
        assert (size, height, profile[d]) == (n, h, 2*j), (n,h,d,j)
        witness_checks += 1
    for (n, h), expected in fixed.items():
        width, d = fixed_height_optimum(n, h)
        assert width == expected, (n,h,width,expected)
        assert (n,h,d,width//2) in realized
    for n, expected in independent["ratio_by_n"].items():
        if n >= 2:
            value, _, _ = ratio_optimum(n)
            assert value == expected, (n,value,expected)
    # An independent monotone search, without the Mersenne-cost greedy rule.
    inverse_checks = 0
    for n in range(2,2001):
        expected_ratio, h, width = ratio_optimum(n)
        k = h-1
        left, right, largest = 1, 1 << k, 0
        while left <= right:
            mid = (left+right)//2
            if 2*mid+((1 << k)-mid).bit_count() <= n:
                largest = mid
                left = mid+1
            else:
                right = mid-1
        assert width == 2*largest
        assert expected_ratio == Fraction(width,h)
        inverse_checks += 1
    # A large output-sensitive witness checks stack-free construction.
    n = 100000
    value,h,width = ratio_optimum(n)
    big_tree = construct(n,h,h,width)
    size,actual_height,profile = stats(big_tree)
    assert size==n and actual_height==h and max(profile)==width
    report = {
        "independent_profiles": independent["profiles"],
        "independent_feasibility_cells": independent["checks"],
        "actual_tree_witnesses": witness_checks,
        "fixed_height_optima": len(fixed),
        "greedy_vs_monotone_inverse": inverse_checks,
        "large_witness": {"n":n,"height":h,"width":width,"ratio":str(value)},
        "lean_compiled": False,
    }
    print(json.dumps(report,sort_keys=True))
    Path(__file__).with_name("results.json").write_text(json.dumps(report,indent=2)+"\n")


if __name__ == "__main__":
    main()
