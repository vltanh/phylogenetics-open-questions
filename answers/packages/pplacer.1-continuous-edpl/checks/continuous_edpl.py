#!/usr/bin/env python3
"""Exact piecewise-uniform EDPL; all arithmetic is rational.

Input JSON keys: parent, length, uniform_mass, atom_mass.
Root is vertex 0. For v>0, 0<=parent[v]<v. length[v] and uniform_mass[v]
refer to edge parent[v]--v; length[0]=uniform_mass[0]=0.
Masses sum to one. Atoms may be at any original or subdivision vertex.
"""
from fractions import Fraction as F
import json
import sys


def prepare(data):
    parent = list(data['parent'])
    n = len(parent)
    if not n or parent[0] is not None:
        raise ValueError('vertex zero must be the root, with parent null')
    if any(not isinstance(parent[v], int) or not 0 <= parent[v] < v for v in range(1, n)):
        raise ValueError('parents must precede children')
    values = []
    for key in ['length', 'uniform_mass', 'atom_mass']:
        a = [F(str(x)) for x in data[key]]
        if len(a) != n or any(x < 0 for x in a):
            raise ValueError(key + ' must have one nonnegative value per vertex')
        values.append(a)
    length, uniform, atom = values
    if length[0] or uniform[0] or sum(uniform) + sum(atom) != 1:
        raise ValueError('root edge data must be zero and total mass must equal one')
    return parent, length, uniform, atom


def evaluate(data):
    parent, length, uniform, atom = prepare(data)
    below = atom.copy()
    for v in range(len(parent)-1, 0, -1):
        below[parent[v]] += uniform[v] + below[v]
    expected = sum(length[v] * (2*below[v]*(1-below[v]) +
                   uniform[v]*(1-2*below[v]) - F(2, 3)*uniform[v]**2)
                   for v in range(1, len(parent)))
    correction = sum(length[v]*uniform[v]**2/F(3) for v in range(1, len(parent)))
    total_length = sum(length)
    return {
        'expected_distance': expected,
        'midpoint_expected_distance': expected-correction,
        'midpoint_correction': correction,
        'total_tree_length': total_length,
        'normalized_edpl': expected/total_length if total_length else None,
    }


if __name__ == '__main__':
    data = json.load(open(sys.argv[1])) if len(sys.argv)>1 else {
        'parent': [None, 0], 'length': [0, 6],
        'uniform_mass': [0, 1], 'atom_mass': [0, 0]}
    print(json.dumps({k: None if v is None else str(v) for k, v in evaluate(data).items()}, indent=2))
