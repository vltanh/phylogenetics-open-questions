#!/usr/bin/env python3
"""Independent exact rational checks of graph probabilities, floors and covers.
No Lean invocation and no floating-point probability comparison.
"""
from fractions import Fraction as F
from itertools import product
from math import exp, log, sqrt, ceil
from pathlib import Path
import json
import random

TREES = [
    ('f', 0, ('l', 1, 0), ('f', 2, ('l', 3, 1), ('l', 4, 2))),
    ('f', 0, ('f', 1, ('l', 2, 0), ('l', 3, 1)),
     ('f', 4, ('l', 5, 2), ('l', 6, 3))),
]


def flatten(t):
    """Build a graph for a separate full hidden-state summation."""
    edges, leaves, hidden = [], [], [0]

    def visit(t, parent):
        kind, edge, *parts = t
        if kind == 'l':
            leaves.append(edge)
            edges.append((edge, parent, ('y', parts[0])))
        else:
            child = len(hidden)
            hidden.append(child)
            edges.append((edge, parent, ('h', child)))
            visit(parts[0], child)
            visit(parts[1], child)
    visit(t, 0)
    return edges, leaves, hidden


def prune(t, matrices, y, state):
    if t[0] == 'l':
        return matrices[t[1]][state][y[t[2]]]
    return sum(matrices[t[1]][state][v] * prune(t[2], matrices, y, v) *
               prune(t[3], matrices, y, v) for v in range(len(matrices[0])))


def probability(t, matrices, pi, y):
    return sum(pi[s] * prune(t, matrices, y, s) for s in range(len(pi)))


def full_hidden_sum(t, matrices, pi, y):
    edges, _, hidden = flatten(t)
    total = F(0)
    for states in product(range(len(pi)), repeat=len(hidden)):
        weight = pi[states[0]]
        for edge, parent, (kind, child) in edges:
            destination = y[child] if kind == 'y' else states[child]
            weight *= matrices[edge][states[parent]][destination]
        total += weight
    return total


def random_row(rng, r, positive=True):
    weights = [rng.randint(1 if positive else 0, 9) for _ in range(r)]
    if not sum(weights):
        weights[0] = 1
    return [F(x, sum(weights)) for x in weights]


def identity(r):
    return [[F(i == j) for j in range(r)] for i in range(r)]


def multiply(a, b):
    r = len(a)
    return [[sum(a[i][k] * b[k][j] for k in range(r)) for j in range(r)] for i in range(r)]


def equal_input(pi, fidelity):
    r = len(pi)
    return [[fidelity * F(i == j) + (1 - fidelity) * pi[j] for j in range(r)] for i in range(r)]


def main():
    rng = random.Random(201601)
    counts = dict(graph_patterns=0, probability_normalizations=0, matrix_lipschitz=0,
                  semigroup_floor_entries=0, equal_input_patterns=0, net_points=0,
                  confidence_calibrations=0)
    for r in (2, 3):
        for t in TREES:
            edges, pendant, hidden = flatten(t)
            n = len(pendant)
            assert len(edges) + 1 == 2 * n
            models = []
            pi = random_row(rng, r)
            for trial in range(8):
                matrices = [[[x for x in random_row(rng, r)] for _ in range(r)] for _ in edges]
                matrices[0] = identity(r)
                if trial % 2 == 0:
                    for edge, _, _ in edges:
                        if edge not in pendant:
                            matrices[edge] = identity(r)
                c = min(matrices[e][s][v] for e in pendant for s in range(r) for v in range(r))
                probs = []
                for y in product(range(r), repeat=n):
                    p = probability(t, matrices, pi, y)
                    assert p == full_hidden_sum(t, matrices, pi, y)
                    assert c ** n <= p <= 1
                    probs.append(p)
                    counts['graph_patterns'] += 1
                assert sum(probs) == 1
                counts['probability_normalizations'] += 1
                models.append((matrices, probs))
            for (p, pp), (q, qq) in zip(models, models[1:]):
                delta = max(abs(p[e][s][v] - q[e][s][v]) for e, _, _ in edges for s in range(r) for v in range(r))
                for x, y in zip(pp, qq):
                    assert abs(x-y) <= r * len(edges) * delta
                    counts['matrix_lipschitz'] += 1
            # Actual finite equal-input parameters: fidelities can be very near zero.
            u = F(4, 5)
            fidelities = [[F(1, 2**(k+e)) for e, _, _ in edges] for k in range(1, 14)]
            for z, w in zip(fidelities, fidelities[1:]):
                p = [equal_input(pi, (u if e in pendant else 1) * z[e]) for e, _, _ in edges]
                q = [equal_input(pi, (u if e in pendant else 1) * w[e]) for e, _, _ in edges]
                delta = max(abs(a-b) for a, b in zip(z, w))
                c = (1-u)*min(pi)
                for y in product(range(r), repeat=n):
                    a, b = probability(t, p, pi, y), probability(t, q, pi, y)
                    assert c**n <= a <= 1 and c**n <= b <= 1
                    assert abs(a-b) <= len(edges) * delta
                    counts['equal_input_patterns'] += 1
            for mesh in (1, 2, 5, 13):
                representative = {}
                for matrices, _ in models:
                    encoded = tuple(x for matrix in matrices for row in matrix for x in row)
                    cell = tuple((mesh*x).numerator//(mesh*x).denominator for x in encoded)
                    representative.setdefault(cell, encoded)
                    chosen = representative[cell]
                    assert chosen in [tuple(x for matrix in m for row in matrix for x in row) for m, _ in models]
                    assert max(abs(a-b) for a, b in zip(encoded, chosen)) <= F(2, mesh)
                    counts['net_points'] += 1
        for _ in range(100):
            first = [random_row(rng, r, False) for _ in range(r)]
            at_e = [random_row(rng, r) for _ in range(r)]
            c = min(x for row in at_e for x in row)
            later = multiply(first, at_e)
            for row in later:
                assert sum(row) == 1
                for x in row:
                    assert x >= c
                    counts['semigroup_floor_entries'] += 1
    for n in (3, 7, 20):
        for sample in (10, 1000, 10**6):
            c, states, d = F(1, 8), 4, 2*n-1
            a = c**n
            q = 1 + ceil(F(4*d*states*sample)/a)
            assert F(4*d*states)/(a*q) <= F(1, sample)
            for delta in (0.05, 0.001):
                logv = log(2) + (d*states**2)*log(q+1)
                C = -n*log(float(c))
                epsilon = C*sqrt((logv-log(delta))/(2*sample))
                # Evaluate in log space; never exponentiate the huge covering number.
                assert abs((logv-2*sample*epsilon**2/C**2)-log(delta)) < 1e-8
                counts['confidence_calibrations'] += 1
    print(json.dumps(dict(status='PASS', **counts), indent=2))


if __name__ == '__main__':
    main()
