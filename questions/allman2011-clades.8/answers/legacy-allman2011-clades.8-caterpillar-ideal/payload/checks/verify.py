#!/usr/bin/env python3
"""Independent exact checks for the caterpillar clade-ideal calculation.

This implementation propagates SET PARTITIONS and a clade-event flag.  It never
constructs the rooted gene trees used by coalescent_map.py.  Transition weights
are obtained from the triangular pure-death ODE, not partial fractions.
Requires Python 3 and SymPy.  No simulation or floating-point arithmetic.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import json
import sympy as sp

HERE = Path(__file__).resolve().parent
x, y, z, q = sp.symbols("x y z q")


def rate(k):
    return k * (k - 1) // 2


@lru_cache(None)
def path_weight(k, j):
    """Probability of one specified ordered merger path, ending at j lineages."""
    if j == k:
        return q ** rate(k)
    previous = sp.Poly(path_weight(k, j + 1), q)
    terms = {r[0]: c / (rate(j) - r[0]) for r, c in previous.terms()}
    terms[rate(j)] = -sum(terms.values())
    answer = sp.Add(*(c * q ** r for r, c in terms.items()))
    assert sp.expand(-q * sp.diff(answer, q) + rate(j) * answer
                     - previous.as_expr()) == 0
    assert answer.subs(q, 1) == 0
    return answer


@lru_cache(None)
def paths(forest, hit, steps, target):
    if not steps:
        return {(forest, hit): 1}
    result = defaultdict(int)
    for i, j in combinations(range(len(forest)), 2):
        merged = forest[i] | forest[j]
        following = tuple(sorted([a for h, a in enumerate(forest)
                                  if h not in (i, j)] + [merged]))
        for state, count in paths(following, hit or merged == target,
                                  steps - 1, target).items():
            result[state] += count
    return dict(result)


def population(distribution, survival, target):
    result = defaultdict(lambda: sp.S.Zero)
    for (forest, hit), probability in distribution.items():
        k = len(forest)
        for j in range(1, k + 1):
            weight = path_weight(k, j).subs(q, survival)
            for state, count in paths(forest, hit, k - j, target).items():
                result[state] += probability * weight * count
    return {state: sp.expand(value) for state, value in result.items()}


def species(node, target):
    if isinstance(node, int):
        return {((1 << node,), False): sp.S.One}
    left, right, survival = node
    combined = defaultdict(lambda: sp.S.Zero)
    for (a, ha), pa in species(left, target).items():
        for (b, hb), pb in species(right, target).items():
            combined[(tuple(sorted(a + b)), ha or hb)] += pa * pb
    return population(combined, survival, target)


def main():
    data = json.loads((HERE / "coordinates.json").read_text())
    M = sp.Matrix([[sp.Rational(v) for v in row] for row in data["M"]])
    L = sp.Matrix([[sp.Rational(v) for v in row] for row in data["L"]])
    exponents = [tuple(row) for row in data["monomials"]]
    monomials = sp.Matrix([x**a * y**b * z**c for a, b, c in exponents])
    expected = M * monomials
    tree = ((((0, 1, x), 2, y), 3, z), 4, 0)
    for i, clade in enumerate(data["clades"]):
        target = sum(1 << (ord(a) - ord("A")) for a in clade)
        distribution = species(tree, target)
        assert sp.expand(sum(distribution.values()) - 1) == 0
        probability = sum(v for (_, hit), v in distribution.items() if hit)
        assert sp.expand(probability - expected[i]) == 0, clade
    augmented = sp.Matrix([[1] + [0]*12]).col_join(M)
    assert L * augmented == sp.eye(13)
    assert L.row(0) == sp.Matrix([[1] + [0]*25])

    # Every degree-at-most-two monomial with the same image exponent has
    # the same value at the separating point. This checks ALL quadrics.
    E = exponents[1:]
    bad = [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0]
    basis = [()] + [(i,) for i in range(12)]
    basis += list(combinations_with_replacement(range(12), 2))
    image_values = {}
    for indices in basis:
        exponent = tuple(sum(E[i][j] for i in indices) for j in range(3))
        value = sp.prod(bad[i] for i in indices)
        assert image_values.setdefault(exponent, value) == value
    assert bad[8] - bad[5] * bad[1]**2 == -1
    print("PASS: 25 clade polynomials from independent partition/event recursion")
    print("PASS: exact affine inverse, 13 x 13 identity")
    print("PASS: all 91 degree-at-most-two basis monomials; cubic obstruction")
    print("PASS: pure-death ODE identities and probability normalization")


if __name__ == "__main__":
    main()
