#!/usr/bin/env python3
"""Exact rational inversion of the known-sister (2,1,1) collapsed law.

Only first-interspecific-coalescence categories are used.  The gene-tree
ranking must be known to construct these categories.  Rational factor
intervals are certified by the cubic's sign; displayed time estimates
use floating-point logarithms and are not interval certificates.
"""

from __future__ import annotations

import argparse
from fractions import Fraction as Q
import json
import math


def law(x: Q, y: Q) -> tuple[Q, Q, Q]:
    u, v = y * (2 - x), x * y**3
    return 1 - u / 3 - 5 * v / 18, u / 6 + 2 * v / 9, u / 6 + v / 18


def coordinates(ac: Q, bc: Q) -> tuple[Q, Q]:
    return 8 * bc - 2 * ac, 6 * (ac - bc)


def cubic(u: Q, v: Q, y: Q) -> Q:
    return 2 * y**3 - u * y**2 - v


def feasible(u: Q, v: Q) -> bool:
    return u > 0 and v > 0 and v <= u**3 and u + v <= 2


def invert(ac: Q, bc: Q, bits: int = 64) -> dict:
    """Return exact factor intervals, or an explicit infeasibility result.

    This is a population inversion or a saturated empirical-law fit.
    It does not claim a constrained MLE when empirical proportions lie
    outside the model image.  No approximate root-finding is used.
    """
    if bits < 0:
        raise ValueError("bits must be nonnegative")
    if ac < 0 or bc < 0 or ac + bc > 1:
        raise ValueError("input must be a probability law")
    u, v = coordinates(ac, bc)
    if not feasible(u, v):
        return {
            "status": "outside_model_image",
            "u": str(u), "v": str(v),
            "note": "Finite empirical frequencies can lie outside the model even when the model is correct; no fitted parameter or constrained MLE is returned.",
        }
    lo, hi = u / 2, min(u, Q(1))
    initial_width = hi - lo
    assert cubic(u, v, lo) < 0 <= cubic(u, v, hi)
    for _ in range(bits):
        mid = (lo + hi) / 2
        if cubic(u, v, mid) <= 0:
            lo = mid
        else:
            hi = mid
    xlo, xhi = 2 - u / lo, 2 - u / hi
    assert 0 <= xlo <= xhi <= 1
    assert cubic(u, v, lo) <= 0 <= cubic(u, v, hi)
    assert hi - lo == initial_width / 2**bits
    xmid, ymid = (xlo + xhi) / 2, (lo + hi) / 2
    return {
        "status": "unique_finite_parameter",
        "u": str(u), "v": str(v),
        "x_interval": [str(xlo), str(xhi)],
        "y_interval": [str(lo), str(hi)],
        "y_width": str(hi - lo),
        "bisection_steps": bits,
        "T3_approx": -math.log(float(xmid)) if xmid > 0 else None,
        "T2_approx": -math.log(float(ymid)),
        "time_note": "Times are approximate; only the rational x/y intervals are certified.",
        "interior": v < u**3 and u + v < 2,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ab", type=int, help="AB-first collapsed count")
    parser.add_argument("ac", type=int, help="AC-first collapsed count")
    parser.add_argument("bc", type=int, help="BC-first collapsed count")
    parser.add_argument("--bits", type=int, default=64)
    parser.add_argument("--duplicated-sister", choices=("A", "B"), default="A")
    args = parser.parse_args()
    if min(args.ab, args.ac, args.bc) < 0 or args.ab + args.ac + args.bc == 0:
        parser.error("counts must be nonnegative and have positive total")
    total = args.ab + args.ac + args.bc
    ac, bc = Q(args.ac, total), Q(args.bc, total)
    if args.duplicated_sister == "B":
        ac, bc = bc, ac
    print(json.dumps(invert(ac, bc, args.bits), indent=2))


if __name__ == "__main__":
    main()
