"""Verify or write exact polynomial solution rows for the finite diagonal problems."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import product
from json import loads
from math import comb, factorial, lcm
from pathlib import Path

from independent import gauss_jordan, matrix_and_rhs, pair_product_system


ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "checks/diagonal-polynomials.json"


def solve_joint(a, b):
    _, matrix, rhs = matrix_and_rhs(2, (a, b), first_only=True)
    return matrix, rhs


def solve_pair(a, _):
    _, matrix, rhs = matrix_and_rhs(2, (a,), first_only=True)
    return matrix, rhs


def grid(degree):
    return [(i, j) for i in range(degree + 1) for j in range(degree + 1 - i)]


def clean(coefficients):
    return {term: c for term, c in coefficients.items() if c}


def add_product(result, a, b, sign=1):
    for (i, j), u in a.items():
        for (s, t), v in b.items():
            result[i + s, j + t] += sign * u * v


def evaluate(poly, a, b):
    return sum(c * a**i * b**j for (i, j), c in poly.items())


def falling_basis(degree):
    polynomials = [[1]]
    for i in range(1, degree + 1):
        previous = polynomials[-1]
        p = [0] + previous
        for j, c in enumerate(previous):
            p[j] -= (i - 1) * c
        polynomials.append(p)
    return [[Fraction(c, factorial(i)) for c in p] for i, p in enumerate(polynomials)]


def interpolate(samples, degree, width):
    basis = falling_basis(degree)
    polynomials = [Counter() for _ in range(width)]
    for i, j in grid(degree):
        for k, poly in enumerate(polynomials):
            delta = sum((-1)**(i + j - a - b) * comb(i, a) * comb(j, b) * samples[a, b][k]
                        for a in range(i + 1) for b in range(j + 1))
            if delta:
                for (s, x), (t, y) in product(enumerate(basis[i]), enumerate(basis[j])):
                    poly[s, t] += delta * x * y
    return [clean(poly) for poly in polynomials]


def derive(problem, denominator, degree):
    at_zero, rhs = problem(0, 0)
    at_left, rhs_left = problem(1, 0)
    at_right, rhs_right = problem(0, 1)
    assert rhs == rhs_left == rhs_right
    matrices = [
        [(int(c), int(x - c), int(y - c))
         for c, x, y in zip(zrow, xrow, yrow, strict=True)]
        for zrow, xrow, yrow in zip(at_zero, at_left, at_right, strict=True)
    ]
    values = {}
    for a, b in grid(degree):
        entries, right = problem(a, b)
        assert entries == [[v0 + v1 * a + v2 * b for v0, v1, v2 in row] for row in matrices]
        assert right == rhs
        q = evaluate(denominator, a, b)
        values[a, b] = [q * u for u in gauss_jordan(entries, right)]
    numerators = interpolate(values, degree, len(rhs))
    for row, constant in zip(matrices, rhs, strict=True):
        residual = Counter()
        for (base, a, b), n in zip(row, numerators, strict=True):
            add_product(residual, {(0, 0): base, (1, 0): a, (0, 1): b}, n)
        add_product(residual, {(0, 0): int(constant)}, denominator, -1)
        assert not clean(residual)
    scale = lcm(*(c.denominator for poly in numerators for c in poly.values()))
    return matrices, rhs, numerators, scale


def lean_polynomial(poly):
    return "[" + ", ".join(f"({i}, {j}, {c})" for (i, j), c in sorted(poly.items())) + "]"


def source():
    raw = loads(DATA.read_text())
    data = {key: {(i, j): c for i, j, c in raw[key]} for key in raw}
    joint = data["joint_numerator"], data["joint_denominator"]
    spatial = data["surrogate_numerator"], data["surrogate_denominator"]
    pair = {(0, 0): 9, (1, 0): 1}, {(0, 0): 9, (1, 0): 13, (2, 0): 2}
    lines = [
        "module", "", "public import LocusHeights.Defs", "", "@[expose] public section", "",
        "namespace LocusHeights", "",
    ]
    diagonals = {}
    for label, problem, data, degree in (
        ("pair", solve_pair, pair, 2),
        ("joint", solve_joint, joint, 15),
        ("spatial", pair_product_system, spatial, 8),
    ):
        target, denominator = data
        matrix, rhs, nums, scale = derive(problem, denominator, degree)
        assert nums[0] == target
        nums = [{k: int(c * scale) for k, c in poly.items()} for poly in nums]
        denominator = {k: c * scale for k, c in denominator.items()}
        diagonals[label] = (nums[0], denominator)
        n = len(nums)
        lines += [f"def {label}Denominator : Poly := {lean_polynomial(denominator)}", ""]
        lines += [f"def {label}Rhs : Fin {n} → ℤ := ![" + ", ".join(str(c) for c in rhs) + "]", ""]
        lines += [f"def {label}Numerators : Fin {n} → Poly := !["]
        lines += [",\n".join("  " + lean_polynomial(c) for c in nums), "]", ""]
        lines += [f"def {label}Matrix : Fin {n} → Fin {n} → Poly := !["]
        lines += [",\n".join("  ![" + ", ".join(f"affine ({x}) ({a}) ({b})" for x,a,b in row) + "]" for row in matrix)]
        lines += ["]", ""]
    gap = Counter()
    add_product(gap, diagonals["joint"][0], diagonals["spatial"][1])
    add_product(gap, diagonals["spatial"][0], diagonals["joint"][1], -1)
    shifted_gap = {(i - 1, j - 1): c for (i, j), c in clean(gap).items()}
    assert all(i >= 0 and j >= 0 and c > 0 for (i, j), c in shifted_gap.items())
    lines += [f"def gapPolynomial : Poly := {lean_polynomial(shifted_gap)}", "", "end LocusHeights", ""]
    return "\n".join(lines)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    target = ROOT / "lean/LocusHeights/Rows.lean"
    generated = source()
    if args.write:
        target.write_text(generated)
    elif target.read_text() != generated:
        raise SystemExit("the generated polynomial solution rows differ")
