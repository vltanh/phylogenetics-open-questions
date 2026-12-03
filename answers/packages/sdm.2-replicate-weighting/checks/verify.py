"""Exact deterministic verification on synthetic distance panels."""

from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

from replicate import (
    axpy, cross_hessian, design_contrasts, dot, fit, gram, multiply,
    panel_matrix, positive_definite, rref, transpose,
)


def identity(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def mean(matrices):
    result = axpy(matrices[0], -1, matrices[0])
    for matrix in matrices:
        result = axpy(result, Q(1, len(matrices)), matrix)
    return result


def quartet_slots(panels):
    return [(p, a, b) for p, leaves in enumerate(panels)
            for a, b in combinations(leaves, 2)]


def test_exact_profile():
    slots = quartet_slots(([0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3, 4]))
    C = design_contrasts(slots)
    n = len(slots)
    for i, j in {(a, b) for _, a, b in slots}:
        mean_direction = [Q((a, b) == (i, j)) for _, a, b in slots]
        assert all(dot(row, mean_direction) == 0 for row in C)

    # A nonzero allowed offset perturbation with both sums constrained.
    shifts = {(0, 0): 1, (1, 0): -1, (0, 1): -1, (1, 1): 1}
    nuisance = [Q(shifts.get((p, a), 0) + shifts.get((p, b), 0)) for p, a, b in slots]
    assert any(nuisance) and all(dot(row, nuisance) == 0 for row in C)
    Sigma = [[Q(i + 1 if i == j else 0) for j in range(n)] for i in range(n)]
    augmented = axpy(Sigma, 7, [[a * b for b in nuisance] for a in nuisance])
    assert gram(transpose(C), Sigma, transpose(C)) == gram(transpose(C), augmented, transpose(C))
    covariance = gram(transpose(C), Sigma, transpose(C))
    assert positive_definite(covariance)
    augmented_system = [row + unit for row, unit in zip(covariance, identity(len(C)))]
    reduced, _ = rref(augmented_system)
    inverse = [row[len(C):] for row in reduced]
    assert multiply(covariance, inverse) == identity(len(C))


def test_population():
    slots = quartet_slots(([0, 1, 2, 3], [0, 1, 2, 3]))
    C = design_contrasts(slots)
    edge_data = (Q(4), Q(5), Q(5), Q(5), Q(5), Q(4))
    M = panel_matrix(slots, C, edge_data * 2, 2)
    precision = identity(len(C))
    H_0 = gram(M, precision, M)
    assert fit(H_0) == (1, 1)
    # Each source error is uniform over positive and negative coordinate axes.
    errors = [tuple(Q(sign, 2) if j == i else Q(0) for j in range(6))
              for i, sign in product(range(6), (-1, 1))]
    raw = [panel_matrix(slots, C, [e + d for e, d in zip(u + tuple(2*x for x in v), edge_data*2)], 2)
           for u, v in product(errors, repeat=2)]
    population = mean([gram(r, precision, r) for r in raw])
    K = axpy(population, -1, H_0)
    assert K[0][1] == K[1][0] == 0 and K[1][1] == 4 * K[0][0] > 0
    s, k0, k1 = H_0[0][0], K[0][0], K[1][1]
    exact = 1 + (k1-k0)/(4*s+k0+k1)
    assert fit(population) == (exact, 2-exact) and exact > 1
    assert mean(raw) == M
    independent_product_expectation = mean([cross_hessian([a, b], precision)
                                            for a, b in product(raw, repeat=2)])
    assert independent_product_expectation == H_0
    return len(raw), len(raw)**2


def test_repeated():
    rng = Random(402)
    count = 0
    for loci in range(2, 6):
        # Loci share a quartet but differ in taxon coverage. Additivity is not
        # needed for the linear profile, so a fixed common mean suffices.
        slots = quartet_slots([list(range(4 + (i % 2))) for i in range(loci)])
        multiplicative = [Q(i + 2) for i in range(loci)]
        true_alpha = [loci / (r * sum(1/x for x in multiplicative)) for r in multiplicative]
        C = design_contrasts(slots)
        mean_panel = [multiplicative[p] * Q(4 + (a+b) % 3) for p, a, b in slots]
        noiseless = panel_matrix(slots, C, mean_panel, loci)
        precision = [[Q(j+1 if i == j else 0) for j in range(len(C))] for i in range(len(C))]
        H_0 = gram(noiseless, precision, noiseless)
        assert fit(H_0) == tuple(true_alpha)
        for count_repeats in range(2, 8):
            for _ in range(6):
                raw = [[d + Q(rng.randint(-15, 15), 500) for d in mean_panel]
                       for _ in range(count_repeats)]
                panels = [panel_matrix(slots, C, y, loci) for y in raw]
                streamed = cross_hessian(iter(panels), precision)
                naive = mean([gram(a, precision, b) for i, a in enumerate(panels)
                              for j, b in enumerate(panels) if i != j])
                assert streamed == naive
                estimate = fit(streamed)
                assert sum(estimate) == loci
                assert max(abs(estimated - actual) for estimated, actual in zip(estimate, true_alpha)) < Q(1, 10)
                count += 1
    return count


def test_curvature_failures():
    for hessian in ([[Q(0), Q(0)], [Q(0), Q(0)]],
                    [[Q(-1), Q(0)], [Q(0), Q(-1)]],
                    [[Q(4), Q(2)], [Q(2), Q(1)]]):
        try:
            fit(hessian)
        except ValueError:
            continue
        raise AssertionError("invalid tangent curvature or infeasible scales were accepted")


if __name__ == "__main__":
    test_exact_profile()
    one, pairs = test_population()
    count = test_repeated()
    test_curvature_failures()
    print(f"Profile invariance, {one} single-noise and {pairs} independent repeat-pair outcomes")
    print(f"{count} incomplete-mask scale reconstructions and 3 invalid solves checked")
