"""Compute any requested initial segment of the exact critical-probability series."""

import argparse

import sympy as sp

from verify import DIRECTION, PATTERNS, R, SPLITS, tree_law, verify_symbolic


def multiply(left, right, order):
    return [sum(left[j] * right[k - j]
                for j in range(max(0, k + 1 - len(right)), min(k + 1, len(left))))
            for k in range(order + 1)]


def add(left, right):
    return [a + b for a, b in zip(left, right)]


def inverse(series, order):
    result = [1 / series[0]]
    for k in range(1, order + 1):
        result.append(-sum(series[j] * result[k - j] for j in range(1, k + 1)) / series[0])
    return result


def compose(coefficients, series, order):
    result = [0] * (order + 1)
    for coefficient in reversed(coefficients):
        result = multiply(result, series, order)
        result[0] += coefficient
    return result


def log_tail(series, order):
    derivative = [(j + 1) * series[j + 1] for j in range(order)]
    ratio = multiply(derivative, inverse(series, order - 1), order - 1)
    return [0] + [ratio[j] / (j + 1) for j in range(order)]


def candidate_rows(c, tree):
    p = sp.Symbol("p_shift")
    result = {}
    for y in PATTERNS:
        base = sp.Poly(sp.expand(tree_law(y, tree, [c + p] * 4, 0)), p)
        stem = sp.Poly(sp.expand(tree_law(y, tree, [c + p] * 4, 1) - base.as_expr()), p)
        result[y] = [[poly.nth(k) for k in range(5)] for poly in (base, stem)]
    return result


def mixture_rows(c):
    x = sp.Symbol("x")
    pendants = [[c + sign * d * x for d in DIRECTION] for sign in (1, -1)]
    result = {}
    for y in PATTERNS:
        def averaged(a):
            return sum(tree_law(y, SPLITS[0], p, a) for p in pendants) / 2

        base = sp.Poly(sp.expand(averaged(0)), x)
        stem = sp.Poly(sp.expand(averaged(1) - base.as_expr()), x)
        result[y] = [[poly.nth(2 * k) for k in range(3)] for poly in (base, stem)]
    return result


def candidate_series(row, pendant, stem, order):
    base, internal = row
    return add(compose(base, pendant, order),
               multiply(stem, compose(internal, pendant, order), order))


def score_gradient_row(row, pendant, stem, data, order):
    base, internal = row
    d_base = [j * base[j] for j in range(1, len(base))]
    d_internal = [j * internal[j] for j in range(1, len(internal))]
    dp = candidate_series((d_base, d_internal), pendant, stem, order)
    da = compose(internal, pendant, order)
    model = candidate_series(row, pendant, stem, order)
    data_over_model = multiply(data, inverse(model, order), order)
    return [multiply(data_over_model, derivative, order)[order] for derivative in (dp, da)]


def fitted_log_tail(rows, data, order):
    gram = sp.zeros(2)
    for y, (base, internal) in rows.items():
        tangent = sp.Matrix([base[1], internal[0]])
        gram += PATTERNS[y] * tangent * tangent.T / base[0]
    inverse_gram = gram.inv()
    pendant = [0]
    stem = [0]
    for k in range(1, order + 1):
        residual = sp.zeros(2, 1)
        for y, row in rows.items():
            residual += PATTERNS[y] * sp.Matrix(score_gradient_row(row, pendant, stem, data[y], k))
        dp, da = inverse_gram * residual
        pendant.append(dp)
        stem.append(da)
    return {
        y: log_tail(candidate_series(row, pendant, stem, order), order)
        for y, row in rows.items()
    }


def critical_coefficients(c, terms):
    c = sp.Rational(c)
    if not 0 < c < sp.Rational(1, 4) or terms < 1:
        raise ValueError("Require 0 < C < 1/4 and at least one term.")
    root, b, o, offsets = verify_symbolic()
    r = c / (1 - 3 * c)
    beta = [root.subs(R, r)]
    denominator = ((b * beta[0] + offsets[0]) * (b - o) / b).subs(R, r)
    data_rows = mixture_rows(c)
    model_rows = [candidate_rows(c, SPLITS[i]) for i in (0, 2)]
    for n in range(1, terms):
        order = n + 2
        alpha = [0] + beta
        data = {
            y: add(base + [0] * (order + 1 - len(base)), multiply(alpha, stem, order))
            for y, (base, stem) in data_rows.items()
        }
        first, third = (fitted_log_tail(rows, data, order) for rows in model_rows)
        residual = sum(mult * multiply(
            data[y], [a - b for a, b in zip(first[y], third[y])], order)[order]
            for y, mult in PATTERNS.items())
        beta.append(-residual / denominator)
    return beta


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("C", type=sp.Rational, help="exact rational mean pendant probability")
    parser.add_argument("terms", type=int, help="number of terms in alpha_c beginning with x^2")
    args = parser.parse_args()
    for n, coefficient in enumerate(critical_coefficients(args.C, args.terms)):
        print(f"x^{2 * (n + 1)}: {coefficient}")
