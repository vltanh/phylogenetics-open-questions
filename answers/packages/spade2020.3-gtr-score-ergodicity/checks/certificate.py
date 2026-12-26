#!/usr/bin/env python3
"""Exact positive-GTR log-time score certificate; not a mixing-time bound.

Input is JSON with rational-string frequencies and a symmetric exchangeability
matrix. With no argument, use example.json. No third-party dependencies.
"""
from fractions import Fraction as F
from pathlib import Path
import json
import sys


def certificate(data):
    pi = [F(str(x)) for x in data["frequencies"]]
    r = [[F(str(x)) for x in row] for row in data["exchangeabilities"]]
    n = len(pi)
    if n < 2 or len(r) != n or any(len(row) != n for row in r):
        raise ValueError("Need at least two states and a square rate matrix")
    if any(p <= 0 for p in pi) or sum(pi) != 1:
        raise ValueError("Frequencies must be strictly positive and sum to one")
    for i in range(n):
        if r[i][i] != 0:
            raise ValueError("The exchangeability diagonal must be zero")
        for j in range(i):
            if r[i][j] <= 0 or r[i][j] != r[j][i]:
                raise ValueError("Off-diagonal exchangeabilities must be positive and symmetric")
    lam = min(r[i][j] for i in range(n) for j in range(n) if i != j)
    kappa = max(sum(r[i][j] * pi[j] for j in range(n) if j != i)
                for i in range(n))
    pi_min = min(pi)
    return {
        "states": n,
        "lambda": str(lam),
        "max_exit_rate": str(kappa),
        "min_frequency": str(pi_min),
        "log_time_score_bound": str(kappa / (lam * pi_min)),
        "interpretation": "For every state pair and t >= 0, |t P_ij'(t)| <= B P_ij(t).",
        "scope": "Fixed positive GTR matrix; invariant/gamma rates allowed when fixed and mixed as in the paper.",
        "not_provided": "Geometric convergence rate, mixing time, or burn-in bound.",
    }


if __name__ == "__main__":
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("example.json")
    print(json.dumps(certificate(json.loads(source.read_text())), indent=2))
