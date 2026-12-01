#!/usr/bin/env python3
"""Evaluate the complete balanced CASTLES moment fibre at requested coordinates.

Input JSON keys: x,y,a,b,c,la,lb,lc,ld. All must be strictly positive and
x,y < 1. This is a floating-point sensitivity calculator, not a confidence
interval or a certified numerical optimizer.
"""
import argparse
import json
import math


def h(x):
    if not 0 < x < 1:
        raise ValueError("survival coordinates must lie strictly between zero and one")
    return x - 1 - math.log(x)


def moments(p):
    if not all(math.isfinite(p[k]) and p[k] > 0 for k in p):
        raise ValueError("all parameters must be finite and strictly positive")
    x, y, a, b, c = (p[k] for k in ("x", "y", "a", "b", "c"))
    q, d = x * y, 3 - 2 * x * y
    u, v = -a * math.log(x), -b * math.log(y)
    da = (-3 * a * h(x) + c * (3 * x - q - 2)) / d
    dc = (-3 * b * h(y) + c * (3 * y - q - 2)) / d
    return q, d, da, dc, {k: p[k] + (u if k in ("la", "lb") else v) + 2 * c / 3
                           for k in ("la", "lb", "lc", "ld")}


def reconstruct(p, z):
    q, d, da, dc, n = moments(p)
    if not math.isfinite(z) or not q < z < 1:
        raise ValueError("fibre coordinate must satisfy x*y < z < 1")
    y, c = q / z, p["c"]
    a = (c * (3 * z - q - 2) - d * da) / (3 * h(z))
    b = (c * (3 * y - q - 2) - d * dc) / (3 * h(y))
    u, v = -a * math.log(z), -b * math.log(y)
    out = dict(x=z, y=y, a=a, b=b, c=c)
    out.update({k: n[k] - (u if k in ("la", "lb") else v) - 2 * c / 3 for k in n})
    return {"parameters": out, "admissible": all(v > 0 and math.isfinite(v) for v in out.values()),
            "unrooted_internal_length": u + v}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parameters", help="JSON parameter file")
    parser.add_argument("coordinates", nargs="+", type=float)
    args = parser.parse_args()
    try:
        with open(args.parameters) as f:
            p = json.load(f)
        if set(p) != {"x", "y", "a", "b", "c", "la", "lb", "lc", "ld"}:
            raise ValueError("expected exactly the nine documented parameter keys")
        print(json.dumps([reconstruct(p, z) for z in args.coordinates], indent=2, allow_nan=False))
    except (ValueError, KeyError, TypeError) as e:
        parser.error(str(e))
