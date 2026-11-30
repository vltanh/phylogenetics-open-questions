#!/usr/bin/env python3
"""Exact finite checks against the literal data in the Lean definitions.

These are reproducible arithmetic checks, not an alternative to Lean elaboration.
No floating-point eigenvalues or approximate comparisons are used.
"""
import ast
import json
import re
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SOURCE = (ROOT / 'lean/TropicalKernels/Defs.lean').read_text()


def literal(name, scale=1):
    start = re.search(r'^def ' + re.escape(name) + r'\b', SOURCE, re.M).start()
    start = SOURCE.index('![', start) + 1
    depth = 0
    for end in range(start, len(SOURCE)):
        if SOURCE[end] == '[':
            depth += 1
        elif SOURCE[end] == ']':
            depth -= 1
            if depth == 0:
                break
    value = ast.literal_eval(SOURCE[start:end+1].replace('![', '['))
    def rational(x):
        return [rational(y) for y in x] if isinstance(x, list) else F(x, scale)
    return rational(value)


def distance(u, v):
    delta = [x-y for x, y in zip(u, v)]
    return max(delta, default=F(0)) - min(delta, default=F(0))


def matrix(points):
    return [[distance(u, v) for v in points] for u in points]


def quadratic(D, c):
    return sum(c[i]*c[j]*D[i][j] for i in range(len(c)) for j in range(len(c)))


def energy(D, p, q):
    return sum((2*p[i]*q[j]-p[i]*p[j]-q[i]*q[j])*D[i][j]
               for i in range(len(p)) for j in range(len(p)))


def ultrametric(row, n, strict):
    edge = dict(zip(combinations(range(n), 2), row))
    assert min(row) > 0
    for a, b, c in combinations(range(n), 3):
        x, y, z = sorted([edge[a, b], edge[a, c], edge[b, c]])
        assert y == z and (x < y if strict else x <= y)


w = literal('witness')
c = literal('witnessWeight')
D = literal('witnessDistance')
E = literal('witnessExponent')
assert matrix(w) == D == E
assert sum(c) == 0 and quadratic(D, c) == 4
for row in w:
    ultrametric([x+3 for x in row], 4, False)
coeff = defaultdict(F)
for i, j in product(range(8), repeat=2):
    coeff[int(E[i][j])] += c[i]*c[j]
assert [coeff[k] for k in range(4)] == [410, -808, 382, 16]
q = F(199, 200)
qvalue = sum(coeff[k]*q**k for k in coeff)
assert qvalue == F(-2313, 250000)
p, n = literal('positiveLaw', 25), literal('negativeLaw', 25)
assert sum(p) == sum(n) == 1 and min(p+n) >= 0
assert energy(D, p, n) == F(-4, 625)

binary = literal('binaryWitness', 200)
BD = literal('binaryDistance', 200)
assert matrix(binary) == BD
assert quadratic(BD, c) == F(171, 100)
assert energy(BD, p, n) == F(-171, 62500)
for row in binary:
    ultrametric(row, 4, True)
    assert max(row) == 3
extension_pairs = 0
for taxa in range(4, 15):
    old_edges = list(combinations(range(4), 2))
    trees = []
    for row in binary:
        edge = dict(zip(old_edges, row))
        extended = [edge[a, b] if b < 4 else F(b)
                    for a, b in combinations(range(taxa), 2)]
        ultrametric(extended, taxa, True)
        assert max(extended) == taxa-1
        trees.append(extended)
    assert matrix(trees) == BD
    extension_pairs += 64

t = literal('tripod')
td = literal('tripodDistance')
tc = literal('tripodWeight')
assert matrix(t) == td and sum(tc) == 0
assert quadratic([[x*x for x in row] for row in td], tc) == 6
for row in t:
    ultrametric([x+2 for x in row], 3, False)

# Exact checks of the two-scale identity, including duplicate observations.
two_scale_checks = 0
for m in [1, 2, 4]:
    points = list(product(range(2), range(m)))
    weights = [F(1) if side == 0 else F(-1) for side, _ in points]
    for a, b in [(F(0), F(0)), (F(0), F(1)), (F(1), F(1)),
                 (F(2), F(1)), (F(2, 7), F(3, 7))]:
        dd = [[F(0) if i == j else a if i[0] == j[0] else b
               for j in points] for i in points]
        for i, j, k in product(range(2*m), repeat=3):
            assert dd[i][k] <= dd[i][j]+dd[j][k]
        for A, B in [(F(3), F(2)), (F(1), F(0)), (F(4), F(4))]:
            K = [[A if z == 0 else B for z in row] for row in dd]
            labels = [tuple(j for j in range(2*m) if dd[i][j] == 0) for i in range(2*m)]
            cls = set(labels)
            gram = B*sum(weights)**2 + (A-B)*sum(
                sum(weights[i] for i in range(2*m) if labels[i] == C)**2 for C in cls)
            assert quadratic(K, weights) == gram >= 0
        two_scale_checks += 1

# Centering: projective shifts and coordinate permutation commute exactly.
u = [F(-3), F(2, 5), F(8), F(1)]
v = [x+F(13, 7) for x in u]
center = lambda x: [z-sum(x)/len(x) for z in x]
perm = [2, 0, 3, 1]
assert center(u) == center(v)
assert center([u[k] for k in perm]) == [center(u)[k] for k in perm]
print(json.dumps(dict(lean_literal_distance_tables='matched', raw_quadratic='4',
    binary_quadratic='171/100', laplace_quadratic=str(qvalue),
    raw_energy='-4/625', binary_energy='-171/62500', squared_tripod='6',
    extension_pair_checks=extension_pairs, two_scale_checks=two_scale_checks), indent=2))
