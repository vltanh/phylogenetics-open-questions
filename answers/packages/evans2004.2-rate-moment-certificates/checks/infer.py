#!/usr/bin/env python3
"""Enclose finite endpoints using rational arithmetic and alternating series.

The caller supplies a second-moment bound and a single Laplace correlation.
"""

from __future__ import annotations

import argparse
from fractions import Fraction as F
import json


def exp_negative_bounds(x: F, terms: int) -> tuple[F, F]:
    """Enclose exp(-x), x >= 0, by Taylor bounds and range reduction."""
    if x < 0 or terms < 1:
        raise ValueError("x must be nonnegative and terms positive")
    y, squares = x, 0
    while y > 1:
        y /= 2
        squares += 1
    term, total = F(1), F(1)
    for k in range(1, 2 * terms + 1):
        term *= -y / k
        total += term
    upper = min(F(1), total)
    term *= -y / (2 * terms + 1)
    lower = max(F(0), total + term)
    for _ in range(squares):
        lower, upper = lower * lower, upper * upper
    return lower, upper


def exp_negative_to_width(x: F, width: F) -> tuple[F, F]:
    if width <= 0:
        raise ValueError("width must be positive")
    terms = 2
    while True:
        lower, upper = exp_negative_bounds(x, terms)
        if upper - lower <= width:
            return lower, upper
        terms *= 2


def negative_log_interval(c: F, width: F = F(1, 10**12)) -> tuple[F, F]:
    """Enclose -log(c).  No floating-point arithmetic or undecidable tie test."""
    c, width = F(c), F(width)
    if not 0 < c <= 1 or width <= 0:
        raise ValueError("require 0 < c <= 1 and positive width")
    # Write c = m / 2^k with 1/2 < m <= 1.  Both logarithms then
    # use the fixed distance bracket [0, 1], even for rare correlations.
    k = c.denominator.bit_length() - c.numerator.bit_length()
    if (c.numerator << k) > c.denominator:
        k -= 1
    mantissa = c * (1 << k)
    part = width / (k + 1)
    left, right = _unit_log(mantissa, part)
    if k:
        lo, hi = _unit_log(F(1, 2), part)
        left, right = left + k * lo, right + k * hi
    return left, right


def _unit_log(c: F, width: F) -> tuple[F, F]:
    """Bound -log(c) on 1/2 <= c <= 1 by bisecting the unit interval."""
    assert F(1, 2) <= c <= 1
    if c == 1:
        return F(0), F(0)
    left, right = F(0), F(1)
    slope_lower = exp_negative_bounds(right, 2)[0]
    assert slope_lower > 0
    while right - left > width:
        middle = (left + right) / 2
        lower, upper = exp_negative_to_width(middle, slope_lower * width / 4)
        if c < lower:
            left = middle
        elif upper < c:
            right = middle
        else:
            # The inverse error is at most (upper - lower) / slope_lower.
            radius = width / 4
            left, right = max(left, middle - radius), min(right, middle + radius)
    return left, right


def identified_interval(c: F, M: F, error: F = F(0), width: F = F(1, 10**12),
                        strictly_positive: bool = False) -> dict:
    """Sharp interval over all finite mean-one laws with second moment <= M."""
    if M < 1 or error < 0 or width <= 0:
        raise ValueError("require M >= 1, error >= 0 and width > 0")
    c_low, c_high = max(F(0), c - error), min(F(1), c + error)
    if c_high <= 0 or c_low > 1 or c_low > c_high:
        return {"feasible": False, "reason": "observation interval misses (0,1]"}
    lower = negative_log_interval(c_high, width)
    z = 1 - M * (1 - c_low)
    if z > 0:
        a, b = negative_log_interval(z, width * M)
        upper = (a / M, b / M)
    else:
        upper = None
    # At correlation one the only length is zero.  Otherwise positivity
    # excludes the upper extremizer when M>1, but does not change the infimum.
    upper_open = bool(strictly_positive and M > 1 and c_low < 1 and upper is not None)
    return {
        "feasible": True,
        "moment_upper_bound": str(M),
        "correlation_interval": [str(c_low), str(c_high)],
        "lower_endpoint_enclosure": [str(x) for x in lower],
        "upper_endpoint_enclosure": None if upper is None else [str(x) for x in upper],
        "lower_endpoint_included": True,
        "upper_endpoint_included": None if upper is None else not upper_open,
        "rate_class": "strictly positive" if strictly_positive else "nonnegative",
        "normalization": "mean rate = 1 and t is the exponent distance",
        "scope": "single-correlation feasibility",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--correlation", type=F, required=True)
    parser.add_argument("--moment-bound", type=F, required=True)
    parser.add_argument("--error", type=F, default=F(0))
    parser.add_argument("--width", type=F, default=F(1, 10**12))
    parser.add_argument("--positive", action="store_true")
    args = parser.parse_args()
    try:
        result = identified_interval(args.correlation, args.moment_bound,
                                     args.error, args.width, args.positive)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
