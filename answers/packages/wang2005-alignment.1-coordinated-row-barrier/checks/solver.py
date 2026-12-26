#!/usr/bin/env python3
"""Exact optimizer for the separated A^L/B^L family."""
from __future__ import annotations
import argparse
from fractions import Fraction
import json


def optimum(p: int, q: int, g: Fraction, d: Fraction, k: int, length: int = 1) -> dict:
    if any(type(x) is not int for x in (p, q, k, length)):
        raise ValueError("Multiplicities, row budget and length must be integers")
    g, d = Fraction(g), Fraction(d)
    if not (1 <= p <= q and k >= 0 and length >= 1 and g >= 0 and d <= 2*g):
        raise ValueError("Require 1 <= p <= q, k >= 0, length >= 1, g >= 0 and d <= 2*g.")
    r = min(k, p)
    base = 2*g*length*p*q
    drift = 2*g*p-(2*g-d)*q
    gain = length*r*(drift-2*g*r)
    moved = r if gain < 0 else 0
    value = base+min(Fraction(0), gain)
    first = None
    if d < 2*g:
        first = max(1, drift // (2*g) + 1) if g else 1
    # With all A rows transferred, the first block consists entirely of gaps.
    right = int(moved < p)
    a = [right]*moved+[0]*(p-moved)
    b = [right]*q
    end = "-"*length if right else ""
    return {
        "p": p, "q": q, "length": length, "gap": str(g), "mismatch": str(d), "budget": k,
        "baseline": str(base), "drift": str(drift), "optimum": str(value),
        "global_optimum": str(d*length*p*q), "changed_rows": moved,
        "first_improving_budget": first, "metric": g > 0 and d > 0,
        "A_positions": a, "B_positions": b,
        "A_rows": ["-"*length+"A"*length if x else "A"*length+end for x in a],
        "B_rows": [end+"B"*length]*q,
        "note": "Exact for the separated homopolymer family and arbitrary row reoptimization."
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("p", type=int)
    ap.add_argument("q", type=int)
    ap.add_argument("budget", type=int)
    ap.add_argument("--gap", default="1")
    ap.add_argument("--mismatch", default="1")
    ap.add_argument("--length", type=int, default=1)
    args = ap.parse_args()
    print(json.dumps(optimum(args.p,args.q,Fraction(args.gap),Fraction(args.mismatch),args.budget,args.length), indent=2))


if __name__ == "__main__":
    main()
