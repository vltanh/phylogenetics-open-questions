#!/usr/bin/env python3
"""Compute polynomial invariants of the fully homogeneous binary tree model."""

import argparse
from collections import defaultdict
from itertools import combinations_with_replacement, product

import sympy as sp


ONE = {(0, 0, 0, 0): 1}


def multiply(left, right):
    result = defaultdict(int)
    for u, a in left.items():
        for v, b in right.items():
            result[tuple(x + y for x, y in zip(u, v))] += a * b
    return dict(result)


def transition_sum(state, child):
    result = defaultdict(int)
    for child_state, polynomial in enumerate(child):
        index = 2 * state + child_state
        for exponent, value in polynomial.items():
            new = exponent[:index] + (exponent[index] + 1,) + exponent[index + 1:]
            result[new] += value
    return dict(result)


def pattern_polynomials(parents, observed):
    count = len(parents) + 1
    if any(not 0 <= parent < child for child, parent in enumerate(parents, 1)):
        raise ValueError('Order vertices so a parent precedes its child and the root is 0')
    if len(set(observed)) != len(observed) or any(not 0 <= v < count for v in observed):
        raise ValueError('Observed indices must be distinct vertices')
    children = [[] for _ in range(count)]
    for child, parent in enumerate(parents, 1):
        children[parent].append(child)

    answers = {}
    for pattern in product(range(2), repeat=len(observed)):
        known = dict(zip(observed, pattern))
        tables = [None] * count
        for v in reversed(range(count)):
            row = []
            for state in range(2):
                if v in known and known[v] != state:
                    row.append({})
                    continue
                value = ONE
                for child in children[v]:
                    value = multiply(value, transition_sum(state, tables[child]))
                row.append(value)
            tables[v] = row
        polynomial = defaultdict(int, tables[0][0])
        for exponent, value in tables[0][1].items():
            polynomial[exponent] += value
        answers[pattern] = dict(polynomial)
    return answers


def coefficient_matrix(polynomials):
    rows = sorted({row for p in polynomials for row in p})
    return sp.Matrix([[p.get(row, 0) for p in polynomials] for row in rows])


def degree_basis(polynomials, names, degree):
    combos = list(combinations_with_replacement(range(len(names)), degree))
    images = []
    for combo in combos:
        value = ONE
        for idx in combo:
            value = multiply(value, polynomials[idx])
        images.append(value)
    matrix = coefficient_matrix(images)
    monomials = [sp.prod(names[i] for i in combo) for combo in combos]
    return [sp.expand(sum(c * item for c, item in zip(vector, monomials)))
            for vector in matrix.nullspace()]


def complete_generators(polynomials, names):
    matrix = coefficient_matrix(polynomials)
    reduced, pivots = matrix.rref()
    linear = [names[j] - sum(reduced[i, j] * names[k] for i, k in enumerate(pivots))
              for j in range(len(names)) if j not in pivots]
    keep = tuple(names[i] for i in pivots)
    params = sp.symbols('a00 a01 a10 a11')

    def expression(polynomial):
        return sum(value * sp.prod(t ** k for t, k in zip(params, exponent))
                   for exponent, value in polynomial.items())

    graph = [names[i] - expression(polynomials[i]) for i in pivots]
    basis = sp.groebner(graph, *params, *keep, domain=sp.QQ, order='lex')
    return linear + [f for f in basis if f.free_symbols.isdisjoint(params)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--parents', type=int, nargs='*', required=True,
                        help='Parents in child order 1 through n; root is 0')
    parser.add_argument('--observed', type=int, nargs='*', required=True,
                        help='Observed vertex indices, in output-label order')
    parser.add_argument('--degree', type=int,
                        help='Return a vector-space basis in this homogeneous degree')
    options = parser.parse_args()
    if options.degree is not None and options.degree < 0:
        parser.error('degree must be nonnegative')
    try:
        images = pattern_polynomials(options.parents, options.observed)
    except ValueError as error:
        parser.error(str(error))
    names = tuple(sp.Symbol('p' + (''.join(map(str, obs)) or '_empty')) for obs in images)
    coefficients = list(images.values())
    if options.degree is None:
        result = complete_generators(coefficients, names)
    else:
        result = degree_basis(coefficients, names, options.degree)
    print('\n'.join(map(str, result)) or 'No nonzero invariant in this output')


if __name__ == '__main__':
    main()
