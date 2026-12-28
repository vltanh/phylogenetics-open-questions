"""Exact rational simplex surveys and a finite nonreconstruction certificate."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod


def chi_square(prior, posterior):
    return sum((x - p) ** 2 / p for p, x in zip(prior, posterior))


def average_information(prior, law):
    return sum(weight * chi_square(prior, point) for point, weight in law.items())


def grid_split(point, denominator):
    """Return a barycentric probability law on the adjacent simplex-grid vertices."""
    scaled = tuple(denominator * x for x in point)
    out = defaultdict(F)

    def visit(at, weight):
        fractional = [i for i, x in enumerate(at) if x.denominator != 1]
        if not fractional:
            out[tuple(x / denominator for x in at)] += weight
            return
        i, j = fractional[:2]
        floor_i, floor_j = at[i].__floor__(), at[j].__floor__()
        plus = min(floor_i + 1 - at[i], at[j] - floor_j)
        minus = min(at[i] - floor_i, floor_j + 1 - at[j])
        for shift, mass in ((plus, minus / (plus + minus)), (-minus, plus / (plus + minus))):
            changed = list(at)
            changed[i] += shift
            changed[j] -= shift
            visit(tuple(changed), weight * mass)

    visit(scaled, F(1))
    assert sum(out.values()) == 1
    assert tuple(sum(w * v[i] for v, w in out.items()) for i in range(len(point))) == point
    return out


def posterior_update(prior, inputs):
    """Unrounded update for independent child experiments, with arbitrary finite alphabets."""
    out = defaultdict(F)
    for input_law in inputs:
        child_prior, matrix, law = input_law
        assert sum(law.values()) == 1
        assert tuple(sum(weight * point[j] for point, weight in law.items())
                     for j in range(len(child_prior))) == child_prior
        assert tuple(sum(prior[i] * matrix[i][j] for i in range(len(prior)))
                     for j in range(len(child_prior))) == child_prior

    for atoms in product(*(law.items() for _, _, law in inputs)):
        numerators = []
        for i, p in enumerate(prior):
            likelihood = prod(
                sum(trans * x / q for trans, x, q in zip(matrix[i], point, child_prior))
                for (child_prior, matrix, _), (point, _) in zip(inputs, atoms)
            )
            numerators.append(p * likelihood)
        z = sum(numerators)
        if z:
            out[tuple(a / z for a in numerators)] += z * prod(weight for _, weight in atoms)
    assert sum(out.values()) == 1
    return out


def survey_round(law, denominator):
    out = defaultdict(F)
    for point, weight in law.items():
        for vertex, mass in grid_split(point, denominator).items():
            out[vertex] += weight * mass
    return out


def revealing(prior):
    return {tuple(F(i == j) for j in range(len(prior))): x for i, x in enumerate(prior)}


def check_pair_bound_at_zero_likelihoods():
    prior = (F(1, 4), F(1, 4), F(1, 2))
    identity = tuple(tuple(F(i == j) for j in range(3)) for i in range(3))
    first = revealing(prior)
    second = {(F(1, 2), F(1, 2), F(0)): F(1, 2), (F(0), F(0), F(1)): F(1, 2)}
    combined = posterior_update(prior, [(prior, identity, first), (prior, identity, second)])
    assert combined == first
    x, y, z = (average_information(prior, law) for law in (first, second, combined))
    m = min(prior)
    assert z <= x+y+(5/m+2/m**2)*x*y
    vertex_law = grid_split((F(1, 7), F(3, 7), F(3, 7)), 8)
    for point in vertex_law:
        assert all((8*x).denominator == 1 for x in point)
        assert sum(point) == 1


def main():
    check_pair_bound_at_zero_likelihoods()
    prior = (F(1, 3), F(2, 3))
    matrix = ((F(17, 25), F(8, 25)), (F(4, 25), F(21, 25)))
    eigenvalue = matrix[0][0] - matrix[1][0]
    m = min(prior)
    c = 5/m + 2/m**2
    box, factor = F(11, 100), F(81, 100)

    def polynomial(x):
        return 2 * eigenvalue**2 * x + c * eigenvalue**4 * x*x

    assert 2 * eigenvalue > 1
    assert polynomial(box) < factor * box
    law = revealing(prior)
    assert average_information(prior, law) == 1
    for _ in range(4):
        conditions = [(prior, matrix, law)] * 2
        updated = posterior_update(prior, conditions)
        assert average_information(prior, updated) <= polynomial(average_information(prior, law))
        law = survey_round(updated, 8)
        assert len(law) <= 9
    bound = average_information(prior, law)
    assert bound < F(2, 25) < box
    assert F(77, 1000) < bound < F(78, 1000)
    print("Exact certificate: nine grid points, depth four, information < 2/25")
    print("Contracting interval [0, 11/100] with factor < 81/100")


if __name__ == "__main__":
    main()
