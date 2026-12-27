"""Score a rooted binary JSON tree against the Yule-Harding model."""
import argparse
import json
from pathlib import Path
from random import Random

from yule import (Mahalanobis, clades, daughters, exact_law, exact_tail, moments_from_law,
                  moments_from_splits, sampled_p, tree_profile)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree", type=Path)
    parser.add_argument("--basis", choices=("clades", "daughters"), default="daughters")
    parser.add_argument("--max-size", type=int, default=4)
    parser.add_argument("--samples", type=int, default=0)
    parser.add_argument("--seed", type=int)
    args = parser.parse_args()
    if args.max_size < 2 or args.samples < 0:
        parser.error("the maximum size must be at least two and the sample count nonnegative")
    tree = json.loads(args.tree.read_text())
    features = (clades if args.basis == "clades" else daughters)(args.max_size)
    n, observed = tree_profile(tree, features)
    if args.samples:
        score = Mahalanobis(*moments_from_splits(n, features))
        p = sampled_p(observed, score, n, features, args.samples, Random(args.seed))
    else:
        weights = exact_law(n, features)
        score = Mahalanobis(*moments_from_law(weights))
        strict, tied = exact_tail(observed, weights, score)
        p = strict + tied
    result = {"leaves": n, "features": features, "counts": observed, "covariance_rank": score.rank,
              "distance_squared": str(score.squared(observed)), "p_upper": str(p)}
    if args.samples:
        result["null_draws"] = args.samples
    else:
        result["tie_mass"] = str(tied)
    print(json.dumps(result))


if __name__ == "__main__":
    main()
