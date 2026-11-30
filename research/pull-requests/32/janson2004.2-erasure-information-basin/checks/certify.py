#!/usr/bin/env python3
"""Check a finite stationary-channel erasure certificate using exact fractions.

Usage: python3 checks/certify.py checks/colouring3.json
The PSD test is an exact rational Schur-complement test on the mean-zero subspace.
This executable is independent of Lean; it is not a proof checker for Lean source.
"""
from fractions import Fraction as Q
from pathlib import Path
import argparse
import json


def dot(x, y):
    return sum((a*b for a, b in zip(x, y)), Q(0))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def psd(a):
    """Symmetric rational matrix is PSD iff each exact Schur step succeeds."""
    a = [list(row) for row in a]
    n = len(a)
    if any(a[i][j] != a[j][i] for i in range(n) for j in range(n)):
        return False
    while a:
        pivot = a[0][0]
        if pivot < 0:
            return False
        if pivot == 0:
            if any(a[0][j] != 0 for j in range(1, len(a))):
                return False
            a = [row[1:] for row in a[1:]]
        else:
            a = [[a[i][j]-a[i][0]*a[0][j]/pivot
                  for j in range(1, len(a))] for i in range(1, len(a))]
    return True


def verify_certificate(data):
    pi = [Q(s) for s in data['prior']]
    mat = [[Q(s) for s in row] for row in data['matrix']]
    b = data['branching']
    require(isinstance(b, int) and not isinstance(b, bool) and b >= 1,
            'branching must be a positive integer')
    q = len(pi)
    require(q >= 2 and len(mat) == q and all(len(row) == q for row in mat), 'invalid dimensions')
    require(all(p > 0 for p in pi) and sum(pi) == 1, 'invalid prior')
    require(all(x >= 0 for row in mat for x in row), 'negative transition')
    require(all(sum(row) == 1 for row in mat), 'matrix is not stochastic')
    require(all(sum(pi[i]*mat[i][j] for i in range(q)) == pi[j] for j in range(q)),
            'prior is not stationary')
    L, r, delta, gamma, t = [Q(data[k]) for k in ('L', 'r', 'delta', 'gamma', 'retention')]
    require(L >= 1 and all(L*p >= 1 for p in pi), 'density bound fails')
    require(r >= 0 and delta > 0 and 0 <= gamma < 1 and 0 < t <= 1,
            'invalid certificate parameters')
    basis = []
    for i in range(q-1):
        v = [Q(0)]*q
        v[i], v[-1] = Q(1), -pi[i]/pi[-1]
        basis.append(v)
    mv = [[dot(row, v) for row in mat] for v in basis]
    gram = [[sum(pi[k]*(r*u[k]*v[k]-mu[k]*nu[k]) for k in range(q))
             for v, nu in zip(basis, mv)] for u, mu in zip(basis, mv)]
    require(psd(gram), 'energy contraction certificate fails')
    C = 7*L*L
    coefficient = b*r*(1+C*r*delta)**(b-1)
    require(coefficient <= gamma, 'basin inequality fails')
    initial = t*(q-1)
    require(initial <= delta, 'erasure initial information outside certified basin')
    return {'states': q, 'branching': b, 'constant': str(C),
            'contraction': str(r), 'basin_coefficient': str(coefficient),
            'gamma': str(gamma), 'initial_information': str(initial),
            'tv_squared_prefactor': str(L*initial),
            'conclusion': 'TV(root=i, root=j)^2 <= tv_squared_prefactor * gamma^depth',
            'proof_status': 'exact rational certificate checked; Lean draft not compiled'}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('certificate', type=Path)
    args = parser.parse_args()
    print(json.dumps(verify_certificate(json.loads(args.certificate.read_text())), indent=2))


if __name__ == '__main__':
    main()
