#!/usr/bin/env python3
"""Exact rational preflight check for the Lean-proved uniform-cost region.

This is an illustrative interface to the theorem, not a formally verified
parser or an implementation of unrestricted string alignment.
"""
import argparse
from fractions import Fraction
import json


def classify(insertion, deletion, substitution, transposition, alphabet_size=3):
    I, D, S, T = map(Fraction, (insertion, deletion, substitution, transposition))
    if min(I, D, S, T) < 0:
        raise ValueError("All four costs must be nonnegative.")
    if alphabet_size < 0:
        raise ValueError("Alphabet size must be nonnegative.")
    threshold = min(2 * S, I + D)
    result = {"threshold": str(threshold), "transposition": str(T),
              "ordinary_alignment_suffices": T >= threshold}
    if T >= threshold:
        result["restricted_equals_unrestricted_for_all_strings"] = True
    elif alphabet_size >= 3:
        result.update({"restricted_equals_unrestricted_for_all_strings": False,
                       "witness": {"source": "AB", "target": "BCA",
                                   "restricted_distance": str(I + threshold),
                                   "unrestricted_distance_upper_bound": str(I + T),
                                   "gap_lower_bound": str(threshold - T)}})
    else:
        result["restricted_equals_unrestricted_for_all_strings"] = None
        result["scope"] = "Necessity for alphabets with fewer than three symbols is not settled here."
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("insertion", "deletion", "substitution", "transposition"):
        parser.add_argument(name, help="Nonnegative integer, decimal, or rational, e.g. 3/2")
    parser.add_argument("--alphabet-size", type=int, default=3)
    args = parser.parse_args()
    try:
        report = classify(args.insertion, args.deletion, args.substitution,
                          args.transposition, args.alphabet_size)
    except (ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    print(json.dumps(report, indent=2))
