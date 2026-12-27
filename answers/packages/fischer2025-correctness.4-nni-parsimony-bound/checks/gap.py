#!/usr/bin/env python3
"""Print the exact NNI score gap from four incident branch leaf counts."""
import argparse
import json
from verify import forest, coefficient

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("sizes", nargs=4, type=int)
parser.add_argument("--score", type=int, required=True)
args = parser.parse_args()
if min(args.sizes) < 1 or args.score < 1:
    parser.error("branch sizes and score must be positive")
p = forest([max(n - 2, 0) for n in args.sizes])
k = args.score
print(json.dumps({"branch_sizes": args.sizes, "score": k,
  "exact_score_gap": 2 * (coefficient(p, k - 1) - coefficient(p, k - 2)),
  "cumulative_score_gap": 2 * coefficient(p, k - 1),
  "interpretation": "positive: old tree strictly beats this NNI neighbour; negative: neighbour wins; zero: tie"}, indent=2))
