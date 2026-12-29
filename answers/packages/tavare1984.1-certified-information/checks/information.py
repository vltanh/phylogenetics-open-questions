#!/usr/bin/env python3
"""Exact information intervals for the constant-size Kingman infinite-sites model.

The joint count recurrence is Griffiths (1982), in the form of
Griffiths and Tavaré (1996), equation (9). The error certificate is derived
in docs/paper.tex. Arithmetic is exact; reported decimal strings are
for display and the rational endpoints are authoritative.
"""
from __future__ import annotations

import argparse
import json
import sys
from decimal import Decimal, localcontext, MAX_EMAX, MIN_EMIN
from fractions import Fraction as F
from typing import Iterator

Jet = tuple[F, F]
ZERO: Jet = (F(0), F(0))


def add(x: Jet, y: Jet) -> Jet:
    return x[0] + y[0], x[1] + y[1]


def scale(a: F, x: Jet) -> Jet:
    return a * x[0], a * x[1]


def multiply(x: Jet, y: Jet) -> Jet:
    return x[0] * y[0], x[1] * y[0] + x[0] * y[1]


def information(x: Jet) -> F:
    p, d = x
    if p == 0:
        if d != 0:
            raise ArithmeticError("a zero mass has nonzero derivative")
        return F(0)
    if p < 0:
        raise ArithmeticError("negative mass")
    return d * d / p


def joint_rows(n: int, theta: F) -> Iterator[list[Jet]]:
    """Yield (P(S=s,K=k), d/dtheta P(S=s,K=k)), k=0,...,n.

    Arrays contain current and previous mutation-count layers only.
    O(n^3) rational storage, O(n^3) operations per yielded layer.
    """
    if n < 1 or theta <= 0:
        raise ValueError("require n>=1 and theta>0")
    theta = F(theta)
    prev: dict[tuple[int, int, int], Jet] = {}
    s = 0
    while True:
        cur: dict[tuple[int, int, int], Jet] = {}
        if s == 0:
            cur[1, 0, 0] = (F(1), F(0))
            cur[1, 1, 1] = (F(1), F(0))
        for i in range(2, n + 1):
            den = theta + i - 1
            da = F(i - 1) / den**2
            a: Jet = (theta / den, da)
            b: Jet = (F(i - 1) / den, -da)
            for r in range(i + 1):
                active = F(r, i)
                both = F(r * (r - 1), i * (i - 1))
                for k in range(r + 1):
                    mut = add(
                        scale(active, prev.get((i, r - 1, k - 1), ZERO)),
                        scale(1 - active, prev.get((i, r, k), ZERO)),
                    )
                    coal = add(
                        scale(both, cur.get((i - 1, r - 1, k), ZERO)),
                        scale(1 - both, cur.get((i - 1, r, k), ZERO)),
                    )
                    cur[i, r, k] = add(multiply(a, mut), multiply(b, coal))
        yield [cur.get((n, n, k), ZERO) for k in range(n + 1)]
        prev = cur
        s += 1


def tail_certificate(n: int, theta: F, cap: int, z: F | None = None) -> F:
    if n < 1 or theta <= 0 or cap < 0:
        raise ValueError("require n>=1, theta>0, cap>=0")
    theta = F(theta)
    z = F(z) if z is not None else 1 + 1 / (2 * theta)
    if not 1 < z < 1 + 1 / theta:
        raise ValueError("require 1<z<1+1/theta")
    G, c, L, V = F(1), F(0), F(0), F(0)
    for j in range(1, n):
        den = j + theta * (1 - z)
        G *= F(j) / den
        c += 1 / (theta + j)
        L += theta * z / den
        V += theta * z * (theta + j) / den**2
    return G * (c**2 + (L**2 + V) / theta**2) / z ** (cap + 1)


def allele_information(n: int, theta: F) -> F:
    return sum((F(j) / (theta * (theta + j)**2) for j in range(1, n)), F(0))


def strict_bounds(n: int, theta: F) -> dict:
    """Positive rational witnesses in the linked Kingman model.

    The witness row can be far into the tail. Its denominator can be much
    larger than the one required for a moderate absolute tolerance.
    """
    from math import factorial, prod

    theta = F(theta)
    if n < 1 or theta <= 0:
        raise ValueError("require n>=1 and theta>0")
    d = n-1
    zero_mass = prod((j/(theta+j) for j in range(1,n)), start=F(1))
    distinct = F(factorial(n), n**d)
    allele_gain = zero_mass*(theta/(theta+d))**d*distinct*(d/(theta+d))**2
    if n <= 2:
        return {"gain_over_sites": F(0), "gain_over_alleles": allele_gain}
    y = 1+1/(2*(theta+1))
    g, score, p0 = F(1), F(1), F(1)
    for j in range(2,n):
        ratio = (theta+1)/(theta+j)
        coefficient = 1/(theta+1)-1/(theta+j)
        g *= (1-ratio)/(1-y*ratio)
        score += 1/(theta+j) + coefficient*y*ratio/(1-y*ratio)
        p0 *= 1-ratio
    r = (theta+1)/(theta+d)
    slope = 1/(theta+1)-1/(theta+d)
    lower = slope*d*distinct*p0*(1-r)*r**d/2
    target = min(F(1,2),lower/8)
    raw = g*score
    lo, hi = 0, 1
    while raw > target*y**hi:
        lo, hi = hi, hi*2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if raw <= target*y**mid:
            hi = mid
        else:
            lo = mid
    row_mass = zero_mass*(theta/(theta+1))**hi
    return {"gain_over_sites": row_mass*(lower/4)**2,
            "gain_over_alleles": allele_gain, "row": hi,
            "conditional_derivative": lower/4, "tilt_tail": raw/y**hi}


def certified_information(n: int, theta: F, cap: int) -> dict:
    if cap < 0:
        raise ValueError("cap must be nonnegative")
    theta = F(theta)
    rows = joint_rows(n, theta)
    joint, sites, mass = F(0), F(0), F(0)
    for s in range(cap + 1):
        row = next(rows)
        marginal = (sum((p for p, _ in row), F(0)),
                    sum((d for _, d in row), F(0)))
        j_info = sum(map(information, row), F(0))
        s_info = information(marginal)
        if j_info < s_info:
            raise ArithmeticError("information contraction failed")
        joint += j_info
        sites += s_info
        mass += marginal[0]
    error = tail_certificate(n, theta, cap)
    alleles = allele_information(n, theta)
    return {
        "n": n, "theta": theta, "cap": cap, "covered_mass": mass,
        "tail_error": error,
        "joint": (joint, joint + error),
        "sites": (sites, sites + error),
        "alleles": (alleles, alleles),
        "gain_over_sites": (joint - sites, joint - sites + error),
        "gain_over_alleles": (joint - alleles, joint + error - alleles),
    }


def decimal_preview(value: F) -> str:
    """A compact preview that does not overflow binary64 for valid inputs."""
    with localcontext() as context:
        context.prec = 17
        context.Emax = MAX_EMAX
        context.Emin = MIN_EMIN
        return format(Decimal(value.numerator) / Decimal(value.denominator), ".16g")


def display(value):
    if isinstance(value, F):
        return {"rational": str(value), "decimal": decimal_preview(value)}
    if isinstance(value, dict):
        return {k: display(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [display(v) for v in value]
    return value


def main() -> None:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("theta", type=F)
    parser.add_argument("--cap", type=int, default=50)
    parser.add_argument("--tolerance", type=F)
    parser.add_argument("--full-rationals", action="store_true")
    parser.add_argument("--strict", action="store_true",
                        help="include analytic lower bounds and a high-count witness row")
    args = parser.parse_args()
    cap = args.cap
    if args.tolerance is not None:
        if args.tolerance <= 0:
            parser.error("tolerance must be positive")
        error = tail_certificate(args.n, args.theta, cap)
        z = 1 + 1 / (2 * args.theta)
        while error > args.tolerance:
            cap += 1
            error /= z
    result = certified_information(args.n, args.theta, cap)
    if args.strict:
        if args.n < 3:
            result["gain_over_sites"] = (F(0), F(0))
        if args.n == 1:
            result["gain_over_alleles"] = (F(0), F(0))
        witness = strict_bounds(args.n, args.theta)
        for name in ("gain_over_sites", "gain_over_alleles"):
            lower, upper = result[name]
            result[name] = (max(witness[name], lower), upper)
        result["strict_bounds"] = witness
    if args.full_rationals:
        print(json.dumps(display(result), indent=2))
    else:
        print(json.dumps(result, default=decimal_preview, indent=2))


if __name__ == "__main__":
    main()
