#!/usr/bin/env python3
"""Exact likelihood-ratio decision for the promised pair of ladder models.

Input counts have order AB|CX, AX|BC, BX|AC. Only the latter two counts matter.
This is a two-hypothesis demonstration, not a general network estimator.
"""
import argparse
import json

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("counts",nargs=3,type=int,metavar="N")
args = parser.parse_args()
if any(n < 0 for n in args.counts):
    parser.error("counts must be nonnegative")
_, ax, bx = args.counts
p_left = 1 if ax > bx else 0 if bx > ax else 0.5
print(json.dumps({"probability_choose_A":p_left,
                  "decision":"A" if p_left==1 else "B" if p_left==0 else "fair random tie",
                  "scope":"known ladder pair; fixed quartet only"},indent=2))
