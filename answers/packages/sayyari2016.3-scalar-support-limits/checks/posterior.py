#!/usr/bin/env python3
"""Exact local posterior and sharp scalar-support bounds for a known MSC signal.

All loci must be conditionally independent; q is a normalized topology likelihood
(equivalently, a posterior obtained with the uniform reference topology prior).
Scalar mode requires that every locus calls topology 0 with support >= 1/3.
No assertion is made that an arbitrary bootstrap or SH-like number has this meaning.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as Q
import json
from math import isqrt, prod
from pathlib import Path


def rational(x) -> Q:
    if isinstance(x, float):
        return Q(str(x))
    return Q(x)


def full_posterior(signal, vectors):
    u = rational(signal)
    if not 0 < u < 1:
        raise ValueError("signal must be strictly between zero and one")
    qq = [[rational(v) for v in row] for row in vectors]
    if any(len(row) != 3 or min(row) < 0 or sum(row) != 1 for row in qq):
        raise ValueError("each likelihood vector must have three nonnegative entries summing to one")
    evidence = [prod(((1-u)/3 + u*row[t] for row in qq), start=Q(1))
                for t in range(3)]
    return [v / sum(evidence) for v in evidence]


def subset_products(values):
    out = [(Q(1), 0)]
    for i, a in enumerate(values):
        out += [(value*a, mask | (1 << i)) for value, mask in out]
    return out


def closest_partition(ratios):
    """Maximize the subset product <= sqrt(P), with exact rational comparisons.

    Return (left product, right product, bit mask). Complexity is
    O(n 2^(n/2)) rational comparisons/arithmetic; operands may have many bits.
    """
    a = [rational(v) for v in ratios]
    if any(v < 1 for v in a):
        raise ValueError("ratios must be at least one")
    split = len(a)//2
    left = subset_products(a[:split])
    right = sorted(subset_products(a[split:]))
    total = prod(a)
    best, best_mask = Q(1), 0
    for lvalue, lmask in left:
        lo, hi = 0, len(right)
        while lo < hi:
            mid = (lo+hi)//2
            z = lvalue * right[mid][0]
            if z*z <= total:
                lo = mid+1
            else:
                hi = mid
        if lo:
            rvalue, rmask = right[lo-1]
            value = lvalue*rvalue
            if value > best:
                best = value
                best_mask = lmask | (rmask << split)
    return best, total/best, best_mask


def scalar_bounds(signal, supports):
    u = rational(signal)
    s = [rational(v) for v in supports]
    if not 0 < u < 1:
        raise ValueError("signal must be strictly between zero and one")
    if any(v < Q(1, 3) or v > 1 for v in s):
        raise ValueError("every scalar support must lie in [1/3,1]")
    lows = [max(Q(0), 1-2*v) for v in s]
    highs = [min(v, 1-v) for v in s]
    bases = [(1-u)+3*u*l for l in lows]
    a = [((1-u)+3*u*h)/base for h, base in zip(highs, bases)]
    C = prod((((1-u)+3*u*v)/base for v, base in zip(s, bases)), start=Q(1))
    P = prod(a)
    L, R, mask = closest_partition(a)
    return {
        "minimum": C/(C+1+P),
        "maximum": C/(C+L+R),
        "maximum_partition": [i for i in range(len(s)) if mask & (1 << i)],
        "balanced_product": L == R,
        "left_product": L,
        "right_product": R,
        "ratios": a,
        "called_evidence": C,
        "ratio_product": P,
        "minimum_completion": [[v, l, h] for v, l, h in zip(s, lows, highs)],
        "maximum_completion": [[v, h if mask & (1 << i) else l,
                                 l if mask & (1 << i) else h]
                                for i, (v, l, h) in enumerate(zip(s, lows, highs))],
    }


def reduction(values, cutoff_denominator=100):
    """The explicit Product Partition reduction, including square-test handling.

    A nonsquare product is a known NO instance and maps to a fixed rational NO
    posterior instance. A square product maps to the exact threshold of Theorem 3.3.
    """
    if not values or any(not isinstance(v, int) or isinstance(v, bool) or v < 1 for v in values):
        raise ValueError("Product Partition values must be a nonempty list of positive integers")
    K = cutoff_denominator
    if not isinstance(K, int) or isinstance(K, bool) or K < 2:
        raise ValueError("cutoff_denominator must be an integer >= 2")
    P = prod(values)
    B = isqrt(P)
    if B*B != P:
        # Support one meets every high-support restriction; its posterior is 2/3.
        return {"signal": Q(1, 2), "supports": [Q(1)], "threshold": Q(3, 4),
                "nonsquare_no_instance": True}
    M = K*max(values)
    C = prod(M+2-v for v in values)
    return {"signal": Q(M, M+3), "supports": [1-Q(v-1, M) for v in values],
            "threshold": Q(C, C+2*B), "nonsquare_no_instance": False,
            "M": M, "square_root": B}


def jsonable(value):
    if isinstance(value, Q):
        return str(value)
    if isinstance(value, list):
        return [jsonable(v) for v in value]
    if isinstance(value, dict):
        return {k: jsonable(v) for k, v in value.items()}
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    if "product_partition" in data:
        out = reduction(data["product_partition"], data.get("cutoff_denominator", 100))
        out["sharp_bounds"] = scalar_bounds(out["signal"], out["supports"])
        out["yes"] = out["sharp_bounds"]["maximum"] >= out["threshold"]
    elif "vectors" in data:
        out = {"posterior": full_posterior(data["signal"], data["vectors"])}
    else:
        out = scalar_bounds(data["signal"], data["supports"])
    print(json.dumps(jsonable(out), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
