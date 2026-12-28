"""Exact necessary compatibility screen for rational pair-pattern matrices.

The p, A and B entries in the input JSON are integers or rational/decimal strings.
A is the sister-pair matrix and B pairs a sister with the outgroup. Every matrix must
have common row and column marginal p. A negative residual principal minor is
a certificate of incompatibility with arbitrarily replicated sister laws.
Passing the screen is not a sufficiency claim and no finite-sample p-value is
computed. This reference implementation uses rational arithmetic.
"""

import argparse
import json
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path


def rational(x):
    if type(x) not in (int, str):
        raise ValueError("Use an integer or a quoted decimal or rational.")
    return Fraction(x)


def determinant(matrix):
    """Exact Gaussian elimination with rational pivots."""
    a = [list(row) for row in matrix]
    sign, result = 1, Fraction(1)
    for col in range(len(a)):
        pivot = next((i for i in range(col, len(a)) if a[i][col]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != col:
            a[pivot], a[col] = a[col], a[pivot]
            sign = -sign
        value = a[col][col]
        result *= value
        for i in range(col + 1, len(a)):
            factor = a[i][col] / value
            for j in range(col + 1, len(a)):
                a[i][j] -= factor * a[col][j]
    return sign * result


def screen(data):
    p = [rational(v) for v in data["p"]]
    A = [[rational(v) for v in row] for row in data["A"]]
    B = [[rational(v) for v in row] for row in data["B"]]
    k = len(p)
    if k < 2 or any(v <= 0 for v in p) or sum(p) != 1:
        raise ValueError("p must be a positive probability vector of length at least two.")
    for name, matrix in (("A", A), ("B", B)):
        if len(matrix) != k or any(len(row) != k for row in matrix):
            raise ValueError(f"{name} has incorrect dimensions.")
        if any(v < 0 for row in matrix for v in row):
            raise ValueError(f"{name} has a negative probability.")
        if [sum(row) for row in matrix] != p or [sum(row) for row in zip(*matrix)] != p:
            raise ValueError(f"{name} does not have common row/column marginal p.")
    if any(A[i][j] != A[j][i] for i in range(k) for j in range(k)):
        return {
            "compatible_necessary_conditions": False,
            "certificate": {"kind": "sister_matrix_not_symmetric"},
        }
    residual = [
        [A[i][j] - sum(B[i][t] * B[j][t] / p[t] for t in range(k)) for j in range(k)]
        for i in range(k)
    ]
    det_a, det_b = determinant(A), determinant(B)
    det_d = Fraction(1)
    for value in p:
        det_d *= value
    report = {
        "determinant_margin": str(det_a * det_d - det_b**2),
        "positive_pattern_determinants": det_a > 0 and det_b > 0,
        "principal_minors_checked": 0,
    }
    for size in range(1, k + 1):
        for subset in combinations(range(k), size):
            minor = determinant([[residual[i][j] for j in subset] for i in subset])
            report["principal_minors_checked"] += 1
            if minor < 0:
                report.update(
                    compatible_necessary_conditions=False,
                    certificate={
                        "kind": "negative_schur_principal_minor",
                        "indices_zero_based": list(subset),
                        "value": str(minor),
                    },
                )
                return report
    report.update(compatible_necessary_conditions=True, certificate=None)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", help="Input JSON path (reads stdin if omitted)")
    args = parser.parse_args()
    try:
        data = json.loads(Path(args.input).read_text() if args.input else sys.stdin.read())
        print(json.dumps(screen(data), indent=2))
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
