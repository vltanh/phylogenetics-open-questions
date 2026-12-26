#!/usr/bin/env python3
"""Check a negative JSON certificate without running the decision search.

Usage: python checks/check_certificate.py result.json
"""
import argparse
import json
from verify import verify_local_certificate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate")
    args = parser.parse_args()
    with open(args.certificate, encoding="utf-8") as stream:
        data = json.load(stream)
    if data["common_support"] is not False:
        raise ValueError("this checker expects a negative blocking certificate")
    strings = data["rows"]
    q = len(strings)
    if not q or any(len(row) != q or set(row) - {"0", "1"} for row in strings):
        raise ValueError("invalid binary channel matrix")
    rows = tuple(sum(1 << j for j, bit in enumerate(row) if bit == "1") for row in strings)
    positions = {
        (p["possible_root"], sum(1 << j for j in set(p["excluded_roots"])))
        for p in data["stationary_exclusions"]
    }
    verify_local_certificate(rows, data["degree"], positions, data["blocking_certificate"])
    print(f"Valid blocking certificate: {len(positions)} positions; unequal supports at every height.")


if __name__ == "__main__":
    main()
