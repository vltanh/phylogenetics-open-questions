#!/usr/bin/env python3
"""Exact independent checks; these supplement, and do not execute, the Lean drafts.

Only the Python standard library is needed.  Matrices are built from bit parity,
including Paley matrices not covered by the Walsh construction.  Polynomial
substitutions are expanded sparsely and their coefficient matrices are row-reduced
over finite fields, independently of the leading-monomial argument.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product
import json
from pathlib import Path


def walsh_matrix(d):
    n = 1 << d
    return [[(-1) ** ((i & j).bit_count()) for j in range(n)] for i in range(n)]


def paley_matrix(q):
    assert q % 4 == 3
    residues = {x * x % q for x in range(1, q)}
    return [[1] * (q + 1)] + [
        [1] + [-1 if i == j else (1 if (j - i) % q in residues else -1)
               for j in range(q)] for i in range(q)
    ]


def determinant(a):
    """Fraction-free Bareiss elimination, with exact pivoting."""
    a = [row[:] for row in a]
    n = len(a)
    if n == 0:
        return 1
    sign = 1
    previous = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            j = next((j for j in range(k + 1, n) if a[j][k]), None)
            if j is None:
                return 0
            a[k], a[j] = a[j], a[k]
            sign *= -1
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                numerator = pivot * a[i][j] - a[i][k] * a[k][j]
                assert numerator % previous == 0
                a[i][j] = numerator // previous
            a[i][k] = 0
        previous = pivot
    return sign * a[-1][-1]


def matrix_checks(h, label):
    n = len(h)
    assert all(x in (-1, 1) for row in h for x in row)
    assert h[0] == [1] * n and all(row[0] == 1 for row in h)
    for i in range(n):
        for k in range(n):
            assert sum(h[i][j] * h[k][j] for j in range(n)) == (n if i == k else 0)
    b = [[(1 + h[i][j]) // 2 for j in range(1, n)] for i in range(1, n)]
    c = [[1 - x for x in row] for row in b]
    for i in range(n - 1):
        assert 2 * sum(b[i]) == n - 2
        assert 2 * sum(c[i]) == n
        for k in range(n - 1):
            assert 4 * sum(b[i][j] * b[k][j] for j in range(n - 1)) == (
                (n if i == k else 0) + n - 4)
            assert 4 * sum(c[i][j] * c[k][j] for j in range(n - 1)) == (
                (n if i == k else 0) + n)
    weights = [Fraction((i * i + 3 * i) % 17 - 8, i + 1) for i in range(n - 1)]
    y = [sum(weights[i] * b[i][j] for i in range(n - 1)) for j in range(n - 1)]
    for i in range(n - 1):
        assert n * (n - 2) * weights[i] == (
            4 * (n - 2) * sum(b[i][j] * y[j] for j in range(n - 1))
            - 2 * (n - 4) * sum(y))
    db, dc = determinant(b), determinant(c)
    assert dc != 0
    assert (db != 0) == (n != 2)
    return {"matrix": label, "order": n, "positive_determinant": str(db),
            "negative_determinant": str(dc), "orthogonality_and_inverse": "pass"}


def add(p, q, modulus):
    out = p.copy()
    for a, c in q.items():
        out[a] = (out.get(a, 0) + c) % modulus
        if not out[a]:
            out.pop(a)
    return out


def scale(p, c, modulus):
    return {a: c * x % modulus for a, x in p.items() if c * x % modulus}


def multiply(p, q, modulus):
    out = defaultdict(int)
    for a, u in p.items():
        for b, v in q.items():
            out[tuple(x + y for x, y in zip(a, b))] += u * v
    return {a: c % modulus for a, c in out.items() if c % modulus}


def powers(p, e, modulus):
    n = len(next(iter(p))) if p else 0
    out = {(0,) * n: 1}
    for _ in range(e):
        out = multiply(out, p, modulus)
    return out


def exponent_vectors(n, degree):
    if n == 0:
        yield ()
    else:
        for first in range(degree + 1):
            for tail in exponent_vectors(n - 1, degree - first):
                yield (first,) + tail


def canonical_polynomials(h, modulus, slice_value=None):
    n = len(h)
    if slice_value is None:
        out = [{(1,) + (0,) * (n - 1): 1, (0,) * n: modulus - 1}]
        for row in h[1:]:
            a = tuple(int(x == 1) for x in row)
            b = tuple(int(x == -1) for x in row)
            out.append({a: 1, b: modulus - 1})
        return out
    out = []
    for row in h[1:]:
        a = tuple(int(x == 1) for x in row[1:])
        b = tuple(int(x == -1) for x in row[1:])
        out.append(add({a: slice_value % modulus} if slice_value % modulus else {},
                       {b: modulus - 1}, modulus))
    return out


def composed_monomials(f, degree, modulus):
    nvars = len(next(iter(next(p for p in f if p))))
    one = {(0,) * nvars: 1}
    out = []
    for a in exponent_vectors(len(f), degree):
        p = one
        for i, e in enumerate(a):
            for _ in range(e):
                p = multiply(p, f[i], modulus)
        out.append(p)
    return out


def sparse_rank(polynomials, modulus):
    pivots = {}
    for poly in polynomials:
        p = poly.copy()
        while p:
            lead = max(p)
            if lead not in pivots:
                p = scale(p, pow(p[lead], -1, modulus), modulus)
                pivots[lead] = p
                break
            p = add(p, scale(pivots[lead], -p[lead], modulus), modulus)
    return len(pivots)


def substitute(poly, variables, modulus):
    n = len(variables)
    out = {}
    for a, coeff in poly.items():
        term = {(0,) * n: coeff}
        for i, e in enumerate(a):
            for _ in range(e):
                term = multiply(term, variables[i], modulus)
        out = add(out, term, modulus)
    return out


def polynomial_checks():
    reports = []
    for d, max_degree in ((1, 4), (2, 3), (3, 2)):
        h = walsh_matrix(d)
        n = len(h)
        for prime in (2, 3, 5):
            f = canonical_polynomials(h, prime)
            polys = composed_monomials(f, max_degree, prime)
            rank = sparse_rank(polys, prime)
            assert rank == len(polys)
            reports.append({"coordinates": "independent Fourier", "order": n,
                            "characteristic": prime, "source_degree": max_degree,
                            "expanded_monomials": len(polys), "rank": rank})
            for value in sorted({0, 1, prime - 1}):
                ff = canonical_polynomials(h, prime, value)
                ps = composed_monomials(ff, max_degree, prime)
                rr = sparse_rank(ps, prime)
                assert rr == len(ps)
                reports.append({"coordinates": "fixed normalization", "order": n,
                                "characteristic": prime, "normalization": value,
                                "source_degree": max_degree, "expanded_monomials": len(ps),
                                "rank": rr})
            fourier = []
            for row in h:
                p = {}
                for j, coeff in enumerate(row):
                    e = [0] * n
                    e[j] = 1
                    p[tuple(e)] = coeff % prime
                fourier.append(p)
            fx = [substitute(p, fourier, prime) for p in f]
            if prime == 2:
                assert all(p == {} for p in fx[1:])
                reports.append({"coordinates": "site patterns", "order": n,
                                "characteristic": 2, "all_nontrivial_binomials_zero": True})
            elif d <= 2:
                ps = composed_monomials(fx, max_degree, prime)
                rr = sparse_rank(ps, prime)
                assert rr == len(ps)
                reports.append({"coordinates": "site patterns", "order": n,
                                "characteristic": prime, "source_degree": max_degree,
                                "expanded_monomials": len(ps), "rank": rr})
    return reports


def main():
    matrices = [matrix_checks(walsh_matrix(d), f"Walsh d={d}") for d in range(1, 7)]
    matrices += [matrix_checks(paley_matrix(q), f"Paley q={q}") for q in (11, 19)]
    polynomials = polynomial_checks()
    report = {"arithmetic": "exact integer, rational, and finite-field",
              "lean_compilation": "not run", "matrix_checks": matrices,
              "polynomial_checks": polynomials}
    path = Path(__file__).with_name("results.json")
    path.write_text(json.dumps(report, indent=2) + "\n")
    print(f"PASS: {len(matrices)} exact matrix certificates; "
          f"{len(polynomials)} independent polynomial-expansion/rank checks.")
    print("No Lean compiler, kernel audit, Comparator, or NanoDa was executed.")


if __name__ == "__main__":
    main()
