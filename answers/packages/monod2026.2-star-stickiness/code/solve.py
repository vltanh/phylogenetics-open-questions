"""Compute and test squared tropical means for rational tree data."""

import argparse
import json

from candidate import read_sample, test
from compute import find_mean
from fan import analyze, palm_vector, read_palm
from star import nonunique_at_star, star_test, summarize, vector


def solve(spec, mode=None, unique=False, certificates=False):
    selected = mode or spec.get("space") or ("rooted" if "candidate" in spec else "star")
    if selected == "palm":
        n, sample, support = read_palm(spec)
        z = palm_vector(n, spec["candidate"]) if "candidate" in spec else None
        return {"space": selected, "support": support, **analyze(n, sample, z, certificates)}
    if selected not in {"rooted", "star"}:
        raise ValueError("choose star, rooted or palm")
    n, sample = read_sample(spec)
    if selected == "rooted":
        z = vector(n, spec["candidate"]) if "candidate" in spec else find_mean(n, sample)
        return {"space": selected, **test(n, sample, z, certificates)}
    observations = [summarize(n, y.values(), p) for p, y in sample]
    ok, witness, slope = star_test(n, observations)
    result = {"star_is_mean": ok, "descending_partition": witness,
              "descending_half_slope": str(slope) if witness else None}
    if ok and unique:
        plateau = nonunique_at_star(n, observations)
        result.update({"star_is_unique_rooted_mean": plateau is None,
                       "flat_partition": plateau})
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=argparse.FileType("r"))
    parser.add_argument("--space", choices=["star", "rooted", "palm"],
                        help="override the input space")
    parser.add_argument("--unique", action="store_true",
                        help="include uniqueness in the star test")
    parser.add_argument("--certificates", action="store_true",
                        help="include rooted allocations or primal and dual cone certificates")
    args = parser.parse_args()
    with args.instance:
        problem = json.load(args.instance)
    print(json.dumps(solve(problem, args.space, args.unique, args.certificates), indent=2))
