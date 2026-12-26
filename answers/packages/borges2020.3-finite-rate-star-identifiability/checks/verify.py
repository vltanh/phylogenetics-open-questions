"""Exact population checks and reproducible floating-point inverse examples."""

from fractions import Fraction as Q
from itertools import product
from math import log, prod

import numpy as np

from recover import arbitrary_star, uniform_star

PI = (Q(1, 7), Q(2, 7), Q(1, 7), Q(3, 7))


def det(matrix):
    rows = [[Q(x) for x in row] for row in matrix]
    result = Q(1)
    for j in range(len(rows)):
        pivot = next((i for i in range(j, len(rows)) if rows[i][j]), None)
        if pivot is None:
            return Q(0)
        if pivot != j:
            rows[j], rows[pivot] = rows[pivot], rows[j]
            result *= -1
        diagonal = rows[j][j]
        result *= diagonal
        for i in range(j + 1, len(rows)):
            factor = rows[i][j] / diagonal
            rows[i] = [x - factor * y for x, y in zip(rows[i], rows[j], strict=True)]
    return result


def conditional_mean(f, power, state):
    # Actual F81 marginal conditional on the center state in the rate component.
    return sum((power * Q(x == state) + (1 - power) * PI[x]) * f[x] for x in range(4))


def pencil_tables(cap, atoms, weights, pendants, base):
    leaf_powers = [[base ** (length * atom) for length in pendants] for atom in atoms]
    f = tuple(Q(x == 0) - PI[0] for x in range(4))
    reference = tuple(range(4 * cap, 4 * cap + 2))
    checks = 0
    tables = []
    for last in (False, True):
        table = []
        for i in range(cap + 1):
            row = []
            for j in range(cap + 1):
                leaves = (*range(2 * i), *range(2 * cap, 2 * cap + 2 * j),
                          *(reference if last else ()))
                count = len(leaves)
                denominator = sum(p * v ** count for p, v in zip(PI, f, strict=True))
                raw = sum(weight * sum(
                    PI[s] * prod(conditional_mean(f, powers[t], s) for t in leaves)
                    for s in range(4)
                ) for powers, weight in zip(leaf_powers, weights, strict=True))
                projected = raw / denominator
                expected = sum(weight * base ** (atom * sum(pendants[t] for t in leaves))
                               for atom, weight in zip(atoms, weights, strict=True))
                assert projected == expected
                checks += 1
                row.append(projected)
            table.append(row)
        tables.append(table)
    return tables, checks


def verify_arbitrary():
    total = 0
    for cap, atoms in ((1, (0, 2)), (2, (1, 2)), (2, (0, 1, 3)), (3, (0, 1, 2, 4))):
        pendants = [1 + (i * i % 3) for i in range(4 * cap + 2)]
        weights = [Q(j, sum(range(1, len(atoms) + 1))) for j in range(1, len(atoms) + 1)]
        base = Q(4, 5)
        tables, checks = pencil_tables(cap, atoms, weights, pendants, base)
        total += checks
        m = len(atoms)
        first = [row[:m] for row in tables[0][:m]]
        second = [row[:m] for row in tables[1][:m]]
        assert det(first)
        expected_nodes = [base ** (r * sum(pendants[-2:])) for r in atoms]
        for node in expected_nodes:
            assert det([[second[i][j] - node * first[i][j] for j in range(m)]
                        for i in range(m)]) == 0
            total += 1
        result = arbitrary_star(*tables, tolerance=1e-12)
        assert np.allclose(result["nodes"], list(map(float, expected_nodes[::-1])), rtol=1e-6)
        assert np.allclose(result["weights"], list(map(float, weights[::-1])), rtol=1e-6)
        expected_mean = float(sum(w * r for r, w in zip(atoms, weights, strict=True))) / (
            1 - float(weights[0]) if atoms[0] == 0 else 1
        )
        assert np.allclose(result["rates"], [r / expected_mean for r in atoms[::-1]], rtol=1e-6)
    print(f"Verified {total} exact moment entries and pencil roots, plus four inverse examples.")


def verify_uniform():
    for cap, support in ((1, (Q(2, 3), Q(1))), (2, (Q(2, 7), Q(4, 5))),
                         (3, (Q(1, 10), Q(2, 5), Q(7, 8), Q(1)))):
        w = Q(1, len(support))
        moments = [sum(z**j * w for z in support) for j in range(2 * cap + 1)]
        result = uniform_star(moments, tolerance=1e-12)
        assert np.allclose(result["nodes"], list(map(float, support)), rtol=1e-6)
        assert np.allclose(result["weights"], [float(w)] * len(support), rtol=1e-6)
        assert np.allclose(result["invariant_fraction"], float(w) if support[-1] == 1 else 0)
    print("Verified three equal-pendant moment inversions.")


def collision(cap):
    nodes = [Q(j, 2 * cap + 1) for j in range(1, 2 * cap + 2)]
    exponents = [0, *range(2, 2 * cap + 1)]
    rows = [[z ** d for z in nodes] for d in exponents]
    weights = [(-1) ** k * det([row[:k] + row[k + 1:] for row in rows])
               for k in range(len(nodes))]
    if weights[-1] < 0:
        weights = [-w for w in weights]
    assert all(w != 0 for w in weights)
    mass = sum(w for w in weights if w > 0)
    assert mass == -sum(w for w in weights if w < 0)
    positive = {z: w / mass for z, w in zip(nodes, weights, strict=True) if w > 0}
    negative = {z: -w / mass for z, w in zip(nodes, weights, strict=True) if w < 0}
    assert len(positive) == cap + 1 and len(negative) == cap and 1 in positive
    for d in exponents:
        assert sum(w * z ** d for z, w in positive.items()) == sum(
            w * z ** d for z, w in negative.items())
    return positive, negative


def law_entry(pattern, mixture):
    return sum(w * sum(PI[s] * prod(z * Q(s == x) + (1 - z) * PI[x] for x in pattern)
                       for s in range(4)) for z, w in mixture.items())


def verify_lower():
    full = 0
    for cap in range(1, 6):
        positive, negative = collision(cap)
        for mix in (positive, negative):
            mean = sum(float(w) * -log(float(z)) for z, w in mix.items()) / (1 - float(mix.get(1, 0)))
            assert mean > 0
        if cap <= 2:
            for p in product(range(4), repeat=2 * cap):
                assert law_entry(p, positive) == law_entry(p, negative)
                full += 1
    print(f"Verified five exact alternating collisions and all {full} entries in the first two.")


if __name__ == "__main__":
    verify_arbitrary()
    verify_uniform()
    verify_lower()
