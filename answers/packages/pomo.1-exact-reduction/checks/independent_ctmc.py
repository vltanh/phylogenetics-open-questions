#!/usr/bin/env python3
"""Independent sampling/CTMC checks; no Lean execution or proof claim.

The exact portion enumerates every ordered word, rather than constructing
the block matrix used in the proof. The numerical portion evaluates the
ordinary pruning recursion on resolved binary trees with positive edges.
Requires numpy, scipy, sympy (the package's main exact checker is separate).
"""
from fractions import Fraction
from itertools import combinations, product
import json
import math

import numpy as np
import sympy as sp
from scipy.linalg import expm


def states(q, n):
    out = []
    for a in range(q):
        v = [0] * q
        v[a] = n
        out.append(tuple(v))
    for a, b in combinations(range(q), 2):
        for j in range(1, n):
            v = [0] * q
            v[a], v[b] = j, n - j
            out.append(tuple(v))
    return out


def canonical(q, k):
    return [(a,) * k for a in range(q)] + [
        (a,) * j + (b,) * (k - j)
        for a, b in combinations(range(q), 2)
        for j in range(1, k)
    ]


def word_probability(state, n, word):
    return math.prod(Fraction(state[a], n) for a in word)


def exact_word_checks():
    rows = []
    for q, n, k in product(range(2, 5), range(2, 6), range(1, 5)):
        st = states(q, n)
        words = list(product(range(q), repeat=k))
        table = sp.Matrix([
            [word_probability(s, n, word) for word in words] for s in st
        ])
        want = q + math.comb(q, 2) * min(n - 1, k - 1)
        got = table.rank()
        assert got == want, (q, n, k, got, want)
        # Check the entire law, including three/four-allele words and order.
        assert all(sum(table.row(i)) == 1 for i in range(len(st)))
        reps = {tuple(sp.Rational(word_probability(s, n, w)) for s in st)
                for w in canonical(q, k)}
        zero = (sp.Integer(0),) * len(st)
        assert all(tuple(table[:, j]) in reps or tuple(table[:, j]) == zero
                   for j in range(len(words)))
        rows.append({"q": q, "N": n, "k": k, "rank": got})
    return rows


def moran_generator(q, n):
    st = states(q, n)
    loc = {s: i for i, s in enumerate(st)}
    Q = np.zeros((len(st), len(st)))
    # Strictly positive symmetric mutation rates; neutral Moran drift.
    for i, s in enumerate(st):
        support = [a for a in range(q) if s[a]]
        if len(support) == 1:
            a = support[0]
            for b in range(q):
                if a != b:
                    v = list(s)
                    v[a], v[b] = n - 1, 1
                    Q[i, loc[tuple(v)]] += (a + b + 2) / 37
        else:
            a, b = support
            for sign in (-1, 1):
                v = list(s)
                v[a] += sign
                v[b] -= sign
                Q[i, loc[tuple(v)]] += s[a] * s[b] / n
        Q[i, i] = -sum(Q[i])
    A = Q.T.copy()
    A[-1] = 1
    rhs = np.zeros(len(st))
    rhs[-1] = 1
    pi = np.linalg.solve(A, rhs)
    assert min(pi) > 0
    assert np.max(np.abs(pi @ Q)) < 1e-12
    emission = np.array(st, dtype=float) / n
    return Q, pi, emission


def prune(word, transition, emission):
    """Binary caterpillar with one allele observed at each tip."""
    if len(word) == 1:
        return emission[:, word[0]]
    left = emission[:, word[0]]
    right = prune(word[1:], transition, emission)
    return (transition @ left) * (transition @ right)


def positive_binary_checks():
    results = []
    for q, n in product(range(2, 5), range(2, 6)):
        Q, pi, E = moran_generator(q, n)
        d = len(pi)
        P = expm(0.13 * Q)
        words = canonical(q, n)
        # The zero-side-edge limit is compared directly to the sampling law.
        S0 = np.array([[float(word_probability(s, n, w)) for w in words]
                       for s in states(q, n)])
        S_prune = np.column_stack([prune(w, np.eye(d), E) for w in words])
        assert np.max(np.abs(S0 - S_prune)) < 1e-14
        for t in (1e-5, 1e-3, 1e-2):
            T = expm(t * Q)
            assert T.min() > 0
            S = np.column_stack([prune(w, T, E) for w in words])
            F = S.T @ np.diag(pi) @ P @ S
            singular = np.linalg.svd(F, compute_uv=False)
            assert singular[-1] > 100 * np.finfo(float).eps * singular[0], (
                q, n, t, singular[-1], singular[0])
            assert np.linalg.matrix_rank(F) == d
            results.append({"q": q, "N": n, "side_edge": t,
                            "rank": d, "relative_singular_value":
                            float(singular[-1] / singular[0])})
    return results


if __name__ == "__main__":
    exact = exact_word_checks()
    positive = positive_binary_checks()
    print(json.dumps({"exact_full_word_tables": len(exact),
                      "positive_binary_ctmc_flattenings": len(positive),
                      "minimum_relative_singular_value": min(
                          x["relative_singular_value"] for x in positive),
                      "status": "passed; numerical CTMC checks are supplementary"},
                     indent=2))
