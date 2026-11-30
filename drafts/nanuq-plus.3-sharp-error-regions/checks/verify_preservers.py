#!/usr/bin/env python3
"""Exact finite regression and universal linear certificates for Preservers.lean."""
from fractions import Fraction as F
from itertools import product
from classify_channels import (PERMS, UNIFORM, apply, classify, decompositions, in_cut, in_tree,
                               on_line, on_ray, probes, ray_point, scaled_perm, stochastic)


def rref(rows):
    rows = [list(map(F, row)) for row in rows]
    pivot = 0
    for col in range(len(rows[0])):
        found = next((i for i in range(pivot, len(rows)) if rows[i][col]), None)
        if found is None:
            continue
        rows[pivot], rows[found] = rows[found], rows[pivot]
        v = rows[pivot][col]
        rows[pivot] = [x / v for x in rows[pivot]]
        for i in range(len(rows)):
            if i != pivot and rows[i][col]:
                v = rows[i][col]
                rows[i] = [x - v * y for x, y in zip(rows[i], rows[pivot])]
        pivot += 1
        if pivot == len(rows):
            break
    return [row for row in rows if any(row)]


def affine_row(function, n):
    zero = [F(0)] * n
    constant = function(zero)
    coefficients = []
    for i in range(n):
        x = zero.copy()
        x[i] = 1
        coefficients.append(function(x) - constant)
    return coefficients + [constant]


def implied(row, basis):
    reduced = list(row)
    for b in basis:
        pivot = next(i for i, x in enumerate(b) if x)
        factor = reduced[pivot]
        reduced = [x - factor * y for x, y in zip(reduced, b)]
    return not any(reduced)


def pair(k):
    return tuple(j for j in range(3) if j != k)


def universal_certificates():
    # Every one of the 81 line labels of the four distinct parameter values entails one common line.
    samples = (F(0), F(1, 3), F(2, 3), F(1))
    for labels in product(range(3), repeat=4):
        equations = []
        for s, k in zip(samples, labels):
            j, h = pair(k)
            equations.append(affine_row(lambda x, s=s, j=j, h=h:
                (1 - s) * (x[j] - x[h]) + s * (x[3 + j] - x[3 + h]), 6))
        basis = rref(equations)
        k = next(k for k in range(3) if labels.count(k) >= 2)
        j, h = pair(k)
        assert implied(affine_row(lambda x: x[j] - x[h], 6), basis)
        assert implied(affine_row(lambda x: x[3 + j] - x[3 + h], 6), basis)
    # The 27 assignments entail exactly the structural conclusion used by the Lean proof.
    for labels in product(range(3), repeat=3):
        equations = [affine_row(lambda x, i=i: sum(x[3 * i:3 * i + 3]) - 1, 9)
                     for i in range(3)]
        for i, k in enumerate(labels):
            j, h = pair(k)
            equations.append(affine_row(lambda x, i=i, j=j, h=h: x[3 * i + j] - x[3 * i + h], 9))
            equations.append(affine_row(lambda x, j=j, h=h:
                sum(x[3 * i + j] - x[3 * i + h] for i in range(3)) / 3, 9))
        basis = rref(equations)
        if len(set(labels)) < 3:
            k = next(k for k in range(3) if labels.count(k) >= 2)
            j, h = pair(k)
            for i in range(3):
                assert implied(affine_row(lambda x, i=i: x[3 * i + j] - x[3 * i + h], 9), basis)
        else:
            off = (labels[0] + 1) % 3
            for i in range(3):
                for j in range(3):
                    def residual(x, i=i, j=j):
                        a = 1 - 3 * x[off]
                        expected = (1 + 2 * a) / 3 if j == labels[i] else (1 - a) / 3
                        return x[3 * i + j] - expected
                    assert implied(affine_row(residual, 9), basis)
    return {'four_sample_patterns': 81, 'spoke_assignments': 27}


def determinant(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


def main():
    counts = {'grid_channels': 0, 'singular_channels': 0, 'cut_preservers': 0,
              'tree_preservers': 0, 'counterexamples': 0, 'family_cases': 0,
              'cutoff_examples': 0}
    assert len(probes()) == len(set(probes())) == 10
    assert all(in_tree(p) for p in probes())
    for denominator in range(1, 5):
        rows = [tuple(F(v, denominator) for v in (a, b, denominator - a - b))
                for a in range(denominator + 1) for b in range(denominator + 1 - a)]
        for m in product(rows, repeat=3):
            result = classify(m)
            counts['grid_channels'] += 1
            counts['singular_channels'] += determinant(m) == 0
            for kind, predicate in [('cut', in_cut), ('tree', in_tree)]:
                independent = all(predicate(apply(m, p)) for p in probes())
                assert result[kind]['preserves'] == independent
                counts[kind + '_preservers'] += independent
                if not independent:
                    witness = result[kind]['counterexample']
                    assert witness is not None and in_tree(witness['true_cf'])
                    assert apply(m, witness['true_cf']) == witness['observed_cf']
                    assert not predicate(witness['observed_cf'])
                    counts['counterexamples'] += 1
                threshold = F(1, 2) if kind == 'cut' else F(2, 3)
                error = result['conditional_error_cap']
                if error < threshold:
                    symmetric = any(d['kind'] == 'scaled_permutation' and
                                    d['permutation'] == (0, 1, 2) and
                                    1 - 3 * error / 2 <= d['lambda'] <= 1
                                    for d in result[kind]['decompositions'])
                    assert independent == symmetric
    # Both signs, all six permutations, uniform collapse, and all constant families.
    for a in (F(-1, 2), F(-1, 3), F(0), F(1, 4), F(1, 2), F(1)):
        for permutation in PERMS:
            m = scaled_perm(a, permutation)
            assert stochastic(m)
            result = classify(m)
            assert result['cut']['preserves']
            assert result['tree']['preserves'] == (a >= 0)
            counts['family_cases'] += 1
    for k in range(3):
        for values in product((F(-1, 2), F(0), F(1, 3), F(1)), repeat=3):
            m = tuple(ray_point(k, a) for a in values)
            result = classify(m)
            assert result['cut']['preserves']
            assert result['tree']['preserves'] == all(a >= 0 for a in values)
            counts['family_cases'] += 1
    mt = ((F(1), F(0), F(0)), UNIFORM, UNIFORM)
    mc = scaled_perm(F(-1, 2), (1, 2, 0))
    for m, kind, cap in [(mt, 'tree', F(2, 3)), (mc, 'cut', F(1, 2))]:
        result = classify(m)
        assert result[kind]['preserves'] and result['conditional_error_cap'] == cap
        assert not any(d['kind'] == 'scaled_permutation' and d['permutation'] == (0, 1, 2)
                       for d in result[kind]['decompositions'])
        counts['cutoff_examples'] += 1
    print(counts | universal_certificates())


if __name__ == '__main__':
    main()
