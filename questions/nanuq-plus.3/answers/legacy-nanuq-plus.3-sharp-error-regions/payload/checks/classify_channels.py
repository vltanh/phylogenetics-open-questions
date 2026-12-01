#!/usr/bin/env python3
"""Exact classification of three-state channels preserving quartet CF loci."""
from fractions import Fraction as F
from itertools import permutations
import argparse
import json

PERMS = tuple(permutations(range(3)))
UNIFORM = (F(1, 3),) * 3


def stochastic(matrix):
    return len(matrix) == 3 and all(len(row) == 3 and min(row) >= 0 and sum(row) == 1 for row in matrix)


def ray_point(k, a):
    return tuple((1 + 2 * a) / 3 if j == k else (1 - a) / 3 for j in range(3))


def on_line(p, k):
    j, h = [x for x in range(3) if x != k]
    return p[j] == p[h]


def on_ray(p, k):
    return on_line(p, k) and all(x <= p[k] for x in p)


def in_cut(p):
    return min(p) >= 0 and sum(p) == 1 and any(on_line(p, k) for k in range(3))


def in_tree(p):
    return min(p) >= 0 and sum(p) == 1 and any(on_ray(p, k) for k in range(3))


def apply(matrix, p):
    return tuple(sum(p[i] * matrix[i][j] for i in range(3)) for j in range(3))


def scaled_perm(a, permutation):
    return tuple(ray_point(permutation[i], a) for i in range(3))


def probes():
    return (UNIFORM,) + tuple(ray_point(k, a) for k in range(3)
                              for a in (F(1, 3), F(2, 3), F(1)))


def decompositions(matrix, tree=False):
    line = on_ray if tree else on_line
    out = [{'kind': 'collapse', 'output_coordinate': k} for k in range(3)
           if all(line(row, k) for row in matrix)]
    lower = F(0) if tree else F(-1, 2)
    for permutation in PERMS:
        j = next(j for j in range(3) if j != permutation[0])
        a = 1 - 3 * matrix[0][j]
        if lower <= a <= 1 and matrix == scaled_perm(a, permutation):
            out.append({'kind': 'scaled_permutation', 'lambda': a, 'permutation': permutation})
    return out


def first_witness(matrix, tree=False):
    predicate = in_tree if tree else in_cut
    ordered = sorted(probes(), key=lambda p: p == UNIFORM or 1 in p)
    for p in ordered:
        q = apply(matrix, p)
        if not predicate(q):
            kind = ('boundary_star' if p == UNIFORM else
                    'boundary_infinite_length' if 1 in p else 'positive_finite_length')
            return {'true_cf': p, 'observed_cf': q, 'true_parameter_kind': kind}
    return None


def classify(matrix):
    matrix = tuple(tuple(F(x) for x in row) for row in matrix)
    if not stochastic(matrix):
        raise ValueError('Expected a nonnegative 3x3 matrix with every row summing to one')
    cut = decompositions(matrix)
    tree = decompositions(matrix, tree=True)
    return {'matrix': matrix, 'conditional_error_cap': 1 - min(matrix[i][i] for i in range(3)),
            'cut': {'preserves': bool(cut), 'decompositions': cut,
                    'counterexample': None if cut else first_witness(matrix)},
            'tree': {'preserves': bool(tree), 'decompositions': tree,
                     'counterexample': None if tree else first_witness(matrix, tree=True)}}


def serial(value):
    if isinstance(value, F):
        return str(value)
    if isinstance(value, dict):
        return {k: serial(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [serial(v) for v in value]
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('entries', nargs=9, help='Nine rational entries in row-major order')
    args = parser.parse_args()
    rows = tuple(tuple(F(x) for x in args.entries[i:i + 3]) for i in (0, 3, 6))
    print(json.dumps(serial(classify(rows)), indent=2))


if __name__ == '__main__':
    main()
