"""Exact independent CFN transition enumeration and certificate examples."""

import json
import sys
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from cfn_certificate import (Tree, candidate_from_moments, certify, derivatives, fit,
                             normalize_counts, positive_definite, quartet_products)


TRIPLET = Tree(3, ((0, 3), (1, 3), (2, 3)))
QUARTET = Tree(4, ((0, 4), (1, 4), (2, 5), (3, 5), (4, 5)))
SIX = Tree(6, ((0, 6), (1, 6), (6, 7), (2, 7), (7, 8), (3, 8), (8, 9), (4, 9), (5, 9)))
THETA = (F(3, 8), F(1, 2), F(5, 8), F(7, 16), F(9, 16))


def enumerate_hidden(tree, theta, pattern, diff):
    """Sum products independently of rooting or pruning."""
    nodes = sorted(set(tree.neighbors) - set(range(tree.size)))
    result = F(0)
    for hidden in product((-1, 1), repeat=len(nodes)):
        spins = dict(enumerate(pattern)) | dict(zip(nodes, hidden))
        factors = []
        for e, (u, v) in enumerate(tree.edges):
            sign = spins[u] * spins[v]
            factors.append(F(sign, 2) if e in diff else (1 + sign * theta[e]) / 2)
        result += prod(factors)
    return result


def exact_law(tree, theta):
    return {(1,) + tail: enumerate_hidden(tree, theta, (1,) + tail, ())
            for tail in product((-1, 1), repeat=tree.size - 1)}


def test_exact():
    checks = 0
    for tree in (TRIPLET, QUARTET, SIX):
        theta = tuple(THETA[i % len(THETA)] for i in range(len(tree.edges)))
        law = exact_law(tree, theta)
        assert sum(law.values()) == 1 and min(law.values()) > 0
        for x, p in law.items():
            tests = [()] + [(i,) for i in range(len(theta))]
            tests += list(combinations(range(len(theta)), 2))
            for diff in tests:
                assert tree.probability(theta, x, diff) == enumerate_hidden(tree, theta, x, diff)
                checks += 1
            assert tree.probability(theta, tuple(-a for a in x)) == p
        marginal = tree.correlation(theta)
        for (a, b), expected in marginal.items():
            assert sum(p * x[a] * x[b] for x, p in law.items()) == expected
        assert tuple(tree.edge_squared(marginal)) == tuple(t * t for t in theta)
        candidate, centre = candidate_from_moments(law, tree.size, 12)
        assert candidate.correlation(centre) == marginal
        certificate = certify(candidate, centre, law, F(1, 2 ** 30))
        assert certificate.chi2 == certify(candidate, centre, law).chi2 == 0
        fit_theta, error, steps = fit(certificate, F(1, 2 ** 100))
        assert fit_theta == centre and error == 0 and steps == 0
    return checks


def test_off_model():
    law = exact_law(QUARTET, THETA)
    delta = F(1, 2 ** 32)
    counts = {x: p + delta * prod(x) for x, p in law.items()}
    assert sum(law.values()) == sum(counts.values()) == 1
    assert all(sum(f * x[i] * x[j] for x, f in law.items()) ==
               sum(f * x[i] * x[j] for x, f in counts.items())
               for i, j in combinations(range(4), 2))
    assert sum(f * prod(x) for x, f in counts.items()) == sum(f * prod(x) for x, f in law.items()) + 8 * delta
    tree, centre = candidate_from_moments(counts, 4, 12)
    assert tree.correlation(centre) == QUARTET.correlation(THETA)
    empirical = normalize_counts(counts, 4)
    s = F(1, 2 ** 24)
    c = certify(tree, centre, counts, s)
    chi2, gradient, _ = derivatives(tree, centre, empirical, need_hessian=True)
    assert 0 < chi2 < s * s / 8
    initial = sum(g * g for g in gradient) / (2 * c.curvature)
    assert initial > 0
    tolerance = initial / 25
    point, bound, steps = fit(c, tolerance)
    assert bound <= tolerance and point != centre and steps > 0
    assert all(abs(x - t) < c.radius for x, t in zip(point, centre))
    for offset in product((-1, 1), repeat=len(centre)):
        corner = [t + c.radius * sign for t, sign in zip(centre, offset)]
        _, _, hess = derivatives(tree, corner, empirical, need_hessian=True)
        assert positive_definite([[-x for x in row] for row in hess], c.curvature)
    for bad in (Tree(4, ((0, 4), (2, 4), (1, 5), (3, 5), (4, 5))),
                Tree(4, ((0, 4), (3, 4), (2, 5), (1, 5), (4, 5)))):
        true = quartet_products(tree.correlation(centre), (0, 1, 2, 3))
        alternate = quartet_products(bad.correlation(THETA), (0, 1, 2, 3))
        assert max(true, key=true.get) != max(alternate, key=alternate.get)
        try:
            certify(bad, THETA, counts, s)
        except ValueError as e:
            assert str(e) == "correlation slack is too small"
        else:
            raise AssertionError("a certificate was accepted for the wrong topology")
    return steps, float(bound), float(tolerance), len(tuple(product((-1, 1), repeat=len(centre))))


if __name__ == "__main__":
    pruning_checks = test_exact()
    steps, bound, tolerance, checked_corners = test_off_model()
    result = {
        "independent_pruning_and_derivative_identities": pruning_checks,
        "exact_fit_taxon_counts": [3, 4, 6],
        "off_model_quartet_gradient_iterations": steps,
        "off_model_quartet_certified_log_likelihood_error": bound,
        "off_model_quartet_requested_error": tolerance,
        "off_model_quartet_curvature_checks": checked_corners,
        "wrong_quartet_topology_centres_rejected": 2,
    }
    print(json.dumps(result, indent=2, sort_keys=True))
