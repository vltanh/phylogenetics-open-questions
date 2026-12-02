#!/usr/bin/env python3
"""Exact finite checks of Taylor coefficients and the four-state sign."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from pathlib import Path
import json

MAX_DEGREE = 6


def multiply(first, second):
    result = [0] * (MAX_DEGREE + 1)
    for i, value in enumerate(first):
        for j, other in enumerate(second[:len(result) - i]):
            result[i + j] += value * other
    return result


def add_polynomials(polys):
    return list(map(sum, zip(*polys)))


def without_denominator(numerator, denominator, exponent):
    """Formal series numerator / denominator**exponent."""
    for _ in range(exponent):
        quotient = [0] * len(numerator)
        for k, coefficient in enumerate(numerator):
            quotient[k] = coefficient - sum(
                denominator[j] * quotient[k - j] for j in range(1, k + 1)
            )
        numerator = quotient
    return numerator


def posterior_series(children, chars):
    """Walsh coefficients of the conditional likelihood polynomial."""
    likelihoods = []
    for observation in range(4):
        poly = [1] + [0] * MAX_DEGREE
        for child in children:
            coeff = sum(val * chars[i][observation] for i, val in enumerate(child))
            poly = multiply(poly, [1, coeff])
        likelihoods.append(poly)
    return [
        [Q(sum(val * weights[i] for i, val in enumerate(values)), 4)
         for values in zip(*likelihoods)]
        for weights in [(1, 1, 1, 1), *chars]
    ]


def coefficients(children, chars):
    denominator, *numerators = posterior_series(children, chars)
    squared = add_polynomials([multiply(n, n) for n in numerators])
    variance = without_denominator(squared, denominator, exponent=1)
    third = without_denominator(
        multiply(multiply(numerators[0], numerators[1]), numerators[2]),
        denominator, exponent=2,
    )
    fourth = without_denominator(multiply(squared, squared), denominator, exponent=3)
    return variance, third, [value / 3 for value in fourth]


def expect(distribution, function, arity):
    return Q(sum(function(children) for children in product(distribution, repeat=arity)),
             len(distribution) ** arity)


def verify_quadratic():
    """Compare two different symmetric finite laws with the same variance."""
    recorded = {}
    for q in range(2, 9):
        first = [
            tuple(Q(q * (i == chosen) - 1, q - 1) for i in range(q))
            for chosen in range(q)
        ]
        second = [tuple(-value for value in atom) for atom in first]
        x = sum(v ** 2 for v in first[0]) / q
        total = 0
        for a, b in product(first, second):
            p = [multiply([1, a[i]], [1, b[i]]) for i in range(q)]
            d = [Q(sum(coeffs), q) for coeffs in zip(*p)]
            reduced = [[value - center for value, center in zip(poly, d)]
                       for poly in p]
            normsq = [Q(sum(coeffs), q)
                      for coeffs in zip(*(multiply(poly, poly) for poly in reduced))]
            total += without_denominator(normsq, d, exponent=1)[4]
        coefficient = total / q ** 2 / x ** 2
        assert coefficient == Q(q - 4, q - 1)
        recorded[str(q)] = str(coefficient)
    return recorded


def verify():
    # The affine permutations of the four labels preserve each of these laws.
    # Taylor coefficients are taken under the product reference measure.
    chars = [(1, -1, 1, -1), (1, 1, -1, -1), (1, -1, -1, 1)]
    axial = [tuple(sign if i == j else 0 for i in range(3))
             for j, sign in product(range(3), [-1, 1])]
    positive = [signs for signs in product([-1, 1], repeat=3)
                if signs[0] * signs[1] * signs[2] == 1]
    for law in (axial, positive, [*axial, *positive]):
        vals = lambda statistic, degree, count: expect(
            law, lambda kids: coefficients(kids, chars)[statistic][degree], count)
        v = Q(sum(z[0] ** 2 for z in law), len(law))
        t = Q(sum(z[0] * z[1] * z[2] for z in law), len(law))
        A = Q(sum(sum(w ** 2 for w in z) ** 2 for z in law), 3 * len(law))
        assert vals(0, 4, 2) == 0
        assert vals(0, 5, 2) == -24 * v * t
        # The degree-(3,3) term also contributes when the third moment is nonzero.
        assert vals(0, 6, 2) == 6 * v * A + 6 * t ** 2
        assert vals(1, 4, 2) == 6 * v ** 2
        assert vals(2, 4, 2) - 2 * vals(2, 4, 1) == 10 * v ** 2
        assert vals(0, 6, 3) - 3 * vals(0, 6, 2) == -42 * v ** 3
    signs = {}
    for B in range(9, 101):
        # For the negative eigenvalue, 7(B+1) < 36 sqrt(B) is equivalent
        # to its squared version since both sides are positive.
        sign_poly = 49 * (B + 1) ** 2 - 36 ** 2 * B
        assert sign_poly != 0
        assert (sign_poly < 0) == (B <= 24)
        signs[str(B)] = "positive" if sign_poly < 0 else "negative"
    return {
        "common_variance_pair_coefficients": verify_quadratic(),
        "four_state_reference_posterior_laws": 3,
        "four_state_pair_degree_4": 0,
        "four_state_pair_degree_5_v_times_t": -24,
        "four_state_pair_degree_6_v_times_A": 6,
        "four_state_signed_third_pair_v_squared": 6,
        "four_state_fourth_pair_v_squared": 10,
        "four_state_triple_v_cubed": -42,
        "antiferromagnetic_degree_sign_checks": signs,
    }


if __name__ == "__main__":
    result = verify()
    output = json.dumps(result, indent=2) + "\n"
    path = Path(__file__).with_name("results.json")
    if path.exists():
        assert path.read_text() == output, "committed exact check differs"
    else:
        path.write_text(output)
    print("Critical Potts Taylor coefficients and degree threshold verified.")
