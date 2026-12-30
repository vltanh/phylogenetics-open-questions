"""Produce a star instance or its exact costs for a finite subset limit."""

import argparse
import json
from fractions import Fraction
from itertools import combinations
from math import comb


def describe(n, p, a):
    if not 2 <= p < n < a:
        raise ValueError("Expected integer parameters with 2 <= p < n < a")
    bound = min(2 * (n - 1), n + 2 * (n - p))
    return {
        "n": n,
        "p": p,
        "a": a,
        "letters": 1 + n + comb(n, p),
        "optimum": n * (a + 1),
        "restricted": bound * a,
        "ratio": str(Fraction(bound * a, n * (a + 1))),
        "supremum": str(Fraction(bound, n)),
    }


def instance(n, p, a):
    obj = describe(n, p, a)
    leaves = [f"x{i}" for i in range(n)]
    decoys = {
        "z{" + ",".join(str(i) for i in s) + "}": {leaves[i] for i in s}
        for s in combinations(range(n), p)
    }
    alphabet = ["h", *leaves, *decoys, "gap"]

    def d(x, y):
        if x == y:
            return 0
        if "gap" in (x, y):
            return 3 * a
        if "h" in (x, y):
            return 2 * a if x in decoys or y in decoys else a + 1
        if (x in decoys) == (y in decoys):
            return 2 * a
        block, leaf = (x, y) if x in decoys else (y, x)
        return a if leaf in decoys[block] else 3 * a

    obj.update(
        leaves=[[x] for x in leaves],
        symbols=alphabet,
        score=[[d(x, y) for y in alphabet] for x in alphabet],
    )
    return obj


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="number of leaves")
    parser.add_argument("p", type=int, help="subset limit")
    parser.add_argument("a", type=int, help="integer scale greater than n")
    parser.add_argument(
        "--costs", action="store_true", help="omit the explicit scoring table"
    )
    args = parser.parse_args()
    build = describe if args.costs else instance
    print(json.dumps(build(args.n, args.p, args.a), indent=2))
