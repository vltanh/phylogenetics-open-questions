#!/usr/bin/env python3
"""Exact checks against literal global features, not against copied formulas."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import importlib.util
import json
import random

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("calibrate", ROOT / "software/calibrate.py")
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)


def literal_feature_table(table, k, n):
    d = len(table[0])
    out = []
    for sequence in product(range(4), repeat=n):
        total = [F(0)] * d
        for i in range(n-k+1):
            index = 0
            for a in sequence[i:i+k]:
                index = 4*index + a
            total = [x+y for x, y in zip(total, table[index])]
        out.append(total)
    return out


def independent_fourier(table, n):
    """Direct dot-products (does not use the implementation's fast transform)."""
    sequences = list(product(range(4), repeat=n))
    coefficients = [F(0)]*(n+1)
    for pattern in sequences:
        degree = sum(a != 0 for a in pattern)
        if not degree:
            continue
        vector = [F(0)]*len(table[0])
        for sequence, values in zip(sequences, table):
            parity = sum((a & b).bit_count() for a, b in zip(pattern, sequence)) % 2
            vector = [x + ((-1)**parity)*y/F(4**n) for x, y in zip(vector, values)]
        coefficients[degree] += sum(x*x for x in vector)
    return coefficients


def main():
    rng = random.Random(201403)
    counts = {"literal_global_feature_tables": 0, "mismatch_eigenvalues": 0,
              "inversion_brackets": 0, "exact_overlap_examples": 0}
    for k, n, d in [(1, 1, 2), (1, 3, 2), (2, 2, 1), (2, 3, 2), (2, 4, 1), (3, 3, 2)]:
        for _ in range(3):
            table = [[F(rng.randrange(-4, 5), rng.randrange(1, 4)) for _ in range(d)]
                     for _ in range(4**k)]
            a = mod.feature_coefficients(table, k, n-k+1)
            direct = independent_fourier(literal_feature_table(table, k, n), n)
            assert a + [F(0)]*(n-k) == direct
            counts["literal_global_feature_tables"] += 1
    # Literal Hamming-ball eigenvalue sums, independently evaluated by parity.
    for k in range(1, 7):
        for radius in range(k+1):
            for degree in range(k+1):
                pattern = (1,)*degree + (0,)*(k-degree)
                direct = sum((-1)**(sum((a & b).bit_count() for a, b in zip(pattern, w)) % 2)
                             for w in product(range(4), repeat=k)
                             if sum(x != 0 for x in w) <= radius)
                assert mod.ball_eigenvalue(k, radius, degree) == direct
                counts["mismatch_eigenvalues"] += 1
            if radius < k:
                assert mod.ball_eigenvalue(k, radius, 1) == 3**radius * mod.comb(k-1, radius)
    # Two features whose overlap contributions have opposite signs.
    for n in range(2, 15):
        for op in (-1, 1):
            table = [[mod.sign(1, a) + op*mod.sign(1, b)] for a, b in product(range(4), repeat=2)]
            got = mod.feature_coefficients(table, 2, n-1)
            assert got == [0, 2 if op == -1 else 4*(n-1)-2, 0]
            counts["exact_overlap_examples"] += 1
    # Invert exact population moments over the entire closed rho interval.
    for k in range(1, 7):
        for radius in range(k):
            a = mod.mismatch_coefficients(k, radius, 19)
            assert a[1] > 0
            for rho in [F(0), F(1, 100), F(1, 5), F(1, 2), F(9, 10), F(1)]:
                value = mod.moment(a, rho)
                result = mod.invert(a, value, 40)
                assert result["status"] == "bracketed"
                lo, hi = result["rho_interval"]
                assert lo <= rho <= hi and hi-lo == F(1, 2**40)
                assert mod.moment(a, lo) >= value >= mod.moment(a, hi)
                counts["inversion_brackets"] += 1
        assert mod.invert(mod.mismatch_coefficients(k, k, 19), 0)["status"] == "no_signal"
    # Recover the published exact-count formula as radius zero.
    for k in range(1, 8):
        for rho in [F(0), F(1, 4), F(1, 2), F(1)]:
            assert mod.moment(mod.mismatch_coefficients(k, 0, 17), rho) == \
                34*(1-((1+3*rho)/4)**k)
    print(json.dumps({"status": "passed", "checks": counts}, indent=2))


if __name__ == "__main__":
    main()
