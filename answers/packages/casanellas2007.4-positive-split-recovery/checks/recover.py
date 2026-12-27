#!/usr/bin/env python3
"""Reference Walsh/log inverse, exponential full-table input size. No fitting."""
import argparse
import json
import math


def walsh(values):
    out = list(values)
    n = len(out)
    if not n or n & (n - 1):
        raise ValueError("table length must be a positive power of two")
    step = 1
    while step < n:
        for start in range(0, n, 2 * step):
            for j in range(start, start + step):
                a, b = out[j], out[j + step]
                out[j], out[j + step] = a + b, a - b
        step *= 2
    return out


def spectrum(log_parameters):
    transformed = walsh(log_parameters)
    return [math.exp((transformed[0] - v) / 2) for v in transformed]


def recover(q, normalization_tolerance=1e-12):
    if not q or any(not math.isfinite(x) or x <= 0 for x in q):
        raise ValueError("spectrum must be finite and strictly positive")
    if abs(q[0] - 1) > normalization_tolerance:
        raise ValueError("origin spectrum must be one")
    values = walsh([math.log(x) for x in q])
    result = [-2 * x / len(q) for x in values]
    result[0] = 0.0
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON array containing the positive spectrum")
    args = parser.parse_args()
    with open(args.input) as stream:
        q = json.load(stream)
    t = recover(q)
    reconstructed = spectrum(t)
    print(json.dumps({"log_parameters": t,
                      "max_abs_reconstruction_error": max(abs(a-b) for a,b in zip(q,reconstructed)),
                      "nonpositive_parameters": all(x <= 1e-12 for x in t)}, indent=2))

if __name__ == "__main__":
    main()
