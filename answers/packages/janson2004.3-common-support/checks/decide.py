#!/usr/bin/env python3
"""Decide eventual common support from the zero pattern of a finite channel.

Example:
    python checks/decide.py --rows 011,101,110 --degree 2

Entry j of row i is 1 exactly when the transition i -> j is allowed. The
returned stationary exclusion family is an independently checkable negative
certificate when common_support is false. Worst-case cost is exponential in
the number of states; the exact child-cover computation also depends on degree.
"""
import argparse
import json
from verify import decide, step, local_certificate, verify_local_certificate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", required=True, help="comma-separated 0/1 rows")
    parser.add_argument("--degree", required=True, type=int)
    args = parser.parse_args()
    strings = args.rows.split(",")
    q = len(strings)
    if q == 0 or any(len(row) != q or set(row) - {"0", "1"} for row in strings):
        parser.error("rows must form a nonempty square binary matrix")
    if any("1" not in row for row in strings):
        parser.error("each stochastic-channel row must allow at least one transition")
    if args.degree < 1:
        parser.error("degree must be positive")
    rows = tuple(sum(1 << j for j, bit in enumerate(row) if bit == "1") for row in strings)
    common, depth, certificate = decide(rows, args.degree)
    assert step(rows, args.degree, certificate) == certificate
    result = {
        "rows": strings,
        "degree": args.degree,
        "common_support": common,
        "first_common_support_depth": depth,
        "formal_height_bound": q * (1 << q),
        "initial_position_count": q * (1 << (q - 1)),
        "stationary_exclusions": [
            {"possible_root": a, "excluded_roots": [j for j in range(q) if (s >> j) & 1]}
            for a, s in sorted(certificate)
        ],
    }
    if not common:
        rules = local_certificate(rows, args.degree, certificate)
        verify_local_certificate(rows, args.degree, certificate, rules)
        result["blocking_certificate"] = rules
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
