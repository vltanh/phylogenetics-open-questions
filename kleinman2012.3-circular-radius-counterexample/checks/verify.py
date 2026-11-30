#!/usr/bin/env python3
"""Exact reconstruction of the complete five-taxon counterexample; no solver.

Masks store the side excluding taxon 4. Coefficients use all 25 ordered
coordinates and are divided by 8 for the average of two half-tour scores.
"""
import argparse
import itertools as it
import json
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
N = 5
COORDS = tuple(it.product(range(N), repeat=2))
PAIRS = tuple(it.combinations(range(N), 2))
TRIVIAL = frozenset((1, 2, 4, 8, 15))
BASE = frozenset((3, 7, 12))
OTHER = frozenset((3, 12, 14))
PERMUTATIONS = tuple(it.permutations(range(N)))


def normalize(s):
    return min(s, 31 ^ s)


def relabel(s, permutation):
    return normalize(sum(1 << permutation[i] for i in range(N) if s >> i & 1))


FAMILY = tuple(sorted({tuple(sorted(relabel(s, p) for s in BASE))
                       for p in PERMUTATIONS}))
SYSTEMS = tuple(frozenset(s) | TRIVIAL for s in FAMILY)


def tour(order):
    return frozenset((order[i], order[(i + d) % N])
                     for i in range(N) for d in (-1, 1))


TOURS = frozenset(tour(p) for p in PERMUTATIONS)
CUTS = {s: tuple(int(bool(s >> i & 1) != bool(s >> j & 1))
                 for i, j in COORDS) for s in range(1, 16)}


def cut(s, i, j):
    return int(bool(s >> i & 1) != bool(s >> j & 1))


def circular_splits(cycle):
    return frozenset(s for s in range(1, 16)
                     if sum(cut(s, i, j) for i, j in cycle) == 4)


def compatible_tours(system):
    return tuple(c for c in TOURS if system <= circular_splits(c))


COEFFICIENTS = tuple(tuple(sum(p in c for c in compatible_tours(system))
                           for p in COORDS) for system in SYSTEMS)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def strict_metric(d):
    lookup = dict(zip(COORDS, d))
    assert all(lookup[i, i] == 0 for i in range(N))
    assert all(0 < lookup[i, j] == lookup[j, i] for i, j in PAIRS)
    assert all(lookup[i, k] < lookup[i, j] + lookup[j, k]
               for i, j, k in it.permutations(range(N), 3))


def main(write_data=False, write_report=False):
    assert len(FAMILY) == 30 and len(TOURS) == 12
    # An independent rotation/reversal enumeration agrees with the 120-permutation construction.
    assert TOURS == {tour((0,) + p) for p in it.permutations(range(1, N)) if p[0] < p[-1]}
    for system, a in zip(SYSTEMS, COEFFICIENTS):
        gamma = compatible_tours(system)
        assert len(gamma) == 2
        assert frozenset.intersection(*(circular_splits(c) for c in gamma)) == system
        assert len(system) == 8
        assert any(s & t not in (0, s, t) for s in system for t in system)
        for s in range(1, 16):
            value = dot(a, CUTS[s])
            assert value == 8 if s in system else value > 8
    ratios = []
    split_distances = []
    for i, system in enumerate(SYSTEMS):
        for j, other in enumerate(SYSTEMS):
            if i == j:
                continue
            difference = tuple(b - a for a, b in zip(COEFFICIENTS[i], COEFFICIENTS[j]))
            norm = sum(abs(x) for x in difference)
            gaps = {s: dot(difference, CUTS[s]) for s in system}
            assert all(x >= 0 for x in gaps.values())
            assert all(gaps[s] == 0 for s in TRIVIAL)
            signal = sum(gaps.values())
            assert norm > 0 and norm <= 3 * signal
            ratios.append(F(signal, norm))
            split_distances.append(len(system - other))
    assert min(ratios) == F(1, 3) and min(split_distances) == 1
    index = {system: i for i, system in enumerate(SYSTEMS)}
    for permutation in PERMUTATIONS:
        for i, system in enumerate(SYSTEMS):
            j = index[frozenset(relabel(s, permutation) for s in system)]
            for k, (x, y) in enumerate(COORDS):
                assert COEFFICIENTS[i][k] == COEFFICIENTS[j][N * permutation[x] + permutation[y]]
    si, ui = FAMILY.index(tuple(sorted(BASE))), FAMILY.index(tuple(sorted(OTHER)))
    s_weights3 = {s: (4 if s == 1 else 5 if s == 12 else 3) for s in SYSTEMS[si]}
    u_weights3 = {s: (5 if s == 3 else 4 if s == 8 else 3) for s in SYSTEMS[ui]}
    assert min(s_weights3.values()) == min(u_weights3.values()) == 3
    ds3 = tuple(sum(w * CUTS[s][k] for s, w in s_weights3.items()) for k in range(25))
    du3 = tuple(sum(w * CUTS[s][k] for s, w in u_weights3.items()) for k in range(25))
    midpoint6 = tuple(a + b for a, b in zip(ds3, du3))
    assert max(abs(a - b) for a, b in zip(ds3, du3)) == 2
    strict_metric(ds3)
    strict_metric(du3)
    strict_metric(midpoint6)
    midpoint_scores48 = tuple(dot(a, midpoint6) for a in COEFFICIENTS)
    assert midpoint_scores48[si] == midpoint_scores48[ui] == min(midpoint_scores48) == 444
    report = {
        'systems': len(SYSTEMS), 'unoriented_tours': len(TOURS),
        'compatible_tours_per_system': 2, 'splits_per_system': 8,
        'all_systems_have_incompatible_splits': True,
        'normalization_and_strict_consistency_checks': 30 * 15,
        'ordered_pair_radius_certificates': len(ratios),
        'permutation_system_checks': 120 * 30,
        'minimum_split_difference': 1, 'exact_vector_error_radius': str(min(ratios)),
        'witness_indices': [si, ui],
        'source_minimum_split_weights': ['1', '1'],
        'source_metric_distance': '2/3', 'strict_midpoint_error': '1/3',
        'midpoint_common_minimum_score': '37/4',
        'reconstruction_method_upper_bound': '1/3',
        'lean_compilation': 'not run', 'comparator': 'not run',
    }
    if write_data:
        lines = ['import CircularRadius.Defs', '', 'namespace CircularRadius', '',
                 '/-- Reproducible table; separately checked against the tour definition. -/',
                 'def coefficientTable : Fin 30 → Fin 25 → ℤ :=', '  ![']
        for i, a in enumerate(COEFFICIENTS):
            lines.append('    ![' + ', '.join(map(str, a)) + ']' + (',' if i < 29 else ''))
        lines.extend(['  ]', '', 'end CircularRadius', ''])
        (ROOT / 'lean/CircularRadius/Data.lean').write_text('\n'.join(lines))
    if write_report:
        (ROOT / 'checks/verification.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--write-data', action='store_true')
    parser.add_argument('--write-report', action='store_true')
    args = parser.parse_args()
    main(args.write_data, args.write_report)
