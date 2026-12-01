#!/usr/bin/env python3
"""Exact rational terminal noise, evaluated by N binary-coordinate passes."""
from fractions import Fraction
from pathlib import Path
import argparse
import json
import math

def regularize(p, u):
    """Return exact probabilities; u is a rational number in [0, 1/2]."""
    assert len(p) > 0 and len(p) & (len(p)-1) == 0
    assert all(x >= 0 for x in p) and sum(p) == 1
    assert 0 <= u <= Fraction(1, 2)
    q = list(p)
    n = len(p).bit_length()-1
    for i in range(n):
        step = 1 << i
        for base in range(0, len(q), 2*step):
            for j in range(step):
                a, b = base+j, base+j+step
                x, y = q[a], q[b]
                q[a], q[b] = (1-u)*x + u*y, u*x + (1-u)*y
    return q

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON containing a probabilities array")
    parser.add_argument("--flip", required=True, help="Exact rational flip probability, e.g. 1/100")
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    p = [Fraction(str(x)) for x in data["probabilities"]]
    u = Fraction(args.flip)
    q = regularize(p, u)
    n = len(p).bit_length()-1
    result = {
        "n": n, "flip_probability": str(u), "probabilities": [str(x) for x in q],
        "exact_probability_floor": str(u**n),
        "endpoint_bridge_cost_symbolic": "2*sqrt(N)*arcsin(sqrt(u))",
        "endpoint_bridge_cost_approx": 2*math.sqrt(n)*math.asin(math.sqrt(float(u))),
        "note": "Probabilities and floor are exact rational values. The displayed cost approximation is not interval-certified."
    }
    print(json.dumps(result, indent=2))

if __name__ == "__main__":
    main()
