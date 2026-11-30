#!/usr/bin/env python3
"""Evaluate the finite-parameter logDet phase diagram (floating point, not a certificate)."""
import argparse
import json
import math


def stage(start, stop, rate, decay, tail):
    duration = stop - start
    return (math.exp(-decay * start) * rate / (rate + decay) *
            -math.expm1(-(rate + decay) * duration) +
            math.exp(-rate * duration) * tail)


def evaluate(data):
    tau, hybrid, donor, root = map(float, data["ages"])
    kb, kd, kn, ks, k0 = map(float, data["rates"])
    decay, alpha = float(data["decay"]), float(data["correlation"])
    if not all(math.isfinite(x) for x in [tau, hybrid, donor, root]) or not (
            0 < tau < hybrid < donor < root):
        raise ValueError("finite ages must satisfy 0 < tau < hybrid < donor < root")
    if not all(math.isfinite(x) and x > 0 for x in [kb, kd, kn, ks, k0, decay]):
        raise ValueError("all rates and the decay must be finite and positive")
    if not 0 <= alpha <= 1:
        raise ValueError("correlation must be in [0,1]")
    O = math.exp(-decay * root) * k0 / (k0 + decay)
    C = stage(donor, root, ks, decay, O)
    D = stage(hybrid, donor, kd, decay, C)
    N = stage(hybrid, root, kn, decay, O)
    B = stage(tau, hybrid, kb, decay, 0.0)
    v = math.exp(-kb * (hybrid - tau))
    E0, E1, K = B + v*N - O, B + v*D - C, v*(D+N-2*O)
    if not min(E0, E1, K) > 0:
        raise ArithmeticError("lost positive coefficient in floating point; use higher precision")
    threshold = (math.sqrt(E0) + math.sqrt(E1))**2
    h = (1-alpha)*K
    result = {
        "coefficients": dict(B=B, v=v, D=D, N=N, C=C, O=O),
        "endpoint0": E0, "endpoint1": E1, "curvature": K,
        "critical_correlation": 1-threshold/K,
        "anomaly_interval": None, "conditional_uniform_fraction": 0.0,
        "numerical_status": "floating-point evaluation; not a certified test",
    }
    if h > threshold:
        disc = (h-E0-E1)**2 - 4*E0*E1
        if disc <= 0:
            raise ArithmeticError("phase boundary unresolved in floating point")
        radical = math.sqrt(disc)
        # Rationalized smaller root avoids subtractive cancellation.
        lo = 2*E0/(h+E0-E1+radical)
        hi = (h+E0-E1+radical)/(2*h)
        result.update(anomaly_interval=[lo,hi], conditional_uniform_fraction=radical/h)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON file; rates ordered stem, donor, native, shared, ancestral")
    args = parser.parse_args()
    with open(args.input) as stream:
        print(json.dumps(evaluate(json.load(stream)), indent=2))


if __name__ == "__main__":
    main()
