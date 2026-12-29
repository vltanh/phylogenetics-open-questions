#!/usr/bin/env python3
"""Exact, standard-library checks for the Kleinman 3.4.7 counterexample.

Two independent tree representations are compared: compatible split triples,
and graphs obtained by subdividing edges and adjoining a new labelled leaf.
No floating-point arithmetic or numerical optimization is used here.
"""
from __future__ import annotations

import argparse
import itertools as it
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
N = 6
FULL = (1 << N) - 1
PAIRS = tuple(it.combinations(range(N), 2))
COORDS = tuple(it.product(range(N), repeat=2))
TRIVIAL = frozenset((1, 2, 4, 8, 16, 31))
NONTRIVIAL = tuple(s for s in range(1, 32) if 2 <= s.bit_count() <= 4)
TSTAR = (6, 9, 25)
USTAR = (9, 25, 29)
DUPPER = (3, 3, 2, 3, 4, 2, 4, 4, 2, 3, 5, 3, 4, 5, 3)
DMAT = [[0] * N for _ in range(N)]
for (i, j), value in zip(PAIRS, DUPPER):
    DMAT[i][j] = DMAT[j][i] = value
DVEC = tuple(DMAT[i][j] for i, j in COORDS)


def normalize(mask, universe=FULL):
    mask &= universe
    return min(mask, universe ^ mask)


def compatible(a, b):
    return (a & b) in (0, a, b)


TREES = tuple(t for t in it.combinations(NONTRIVIAL, 3)
              if all(compatible(a, b) for a, b in it.combinations(t, 2)))


def separated(s, i, j):
    return ((s >> i) & 1) != ((s >> j) & 1)


def restricted(t, x):
    universe = FULL ^ (1 << x)
    result = {normalize(s, universe) for s in t}
    return tuple(sorted(s for s in result
                        if s.bit_count() >= 2 and (universe ^ s).bit_count() >= 2))


def bme_coeff(t, i, j):
    if i == j:
        return 0
    return 16 // (2 ** (1 + sum(separated(s, i, j) for s in t)))


def deletion_coeff(t, x, i, j):
    return 0 if x in (i, j) else bme_coeff(restricted(t, x), i, j)


def mixture_coeff(t, i, j):
    return bme_coeff(t, i, j) + sum(deletion_coeff(t, x, i, j) for x in range(N))


def path_blocks(t, i, j):
    """Off-path branches are equivalence classes of cut signatures."""
    path_splits = tuple(s for s in t if separated(s, i, j))
    classes = {}
    for x in range(N):
        if x not in (i, j):
            key = tuple((s >> x) & 1 for s in path_splits)
            classes[key] = classes.get(key, 0) | (1 << x)
    return tuple(sorted(classes.values()))


def f_value(s):
    s = normalize(s)
    if s == 0:
        return 0
    return 6 if min(s.bit_count(), N - s.bit_count()) == 1 else 7


def kleinman_coeff(t, i, j):
    """Literal equation (3.9), scaled by 16, computed as a rational."""
    if i == j:
        return Fraction(0)
    blocks = path_blocks(t, i, j)
    total = 0
    for selected in range(1 << len(blocks)):
        union = sum(b for k, b in enumerate(blocks) if (selected >> k) & 1)
        total += f_value(union | (1 << i)) - f_value(union | (1 << i) | (1 << j))
    return Fraction(16 * total, 2 ** len(blocks))


BASE = tuple(tuple(bme_coeff(t, i, j) for i, j in COORDS) for t in TREES)
MIX = tuple(tuple(mixture_coeff(t, i, j) for i, j in COORDS) for t in TREES)
CUTS = {s: tuple(int(separated(s, i, j)) for i, j in COORDS)
        for s in range(1, 32)}


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def graph_trees(n):
    graphs = [{0: {3}, 1: {3}, 2: {3}, 3: {0, 1, 2}}]
    for k in range(3, n):
        next_graphs = []
        for graph in graphs:
            rename = {v: v + 1 if v >= k else v for v in graph}
            old = {rename[v]: {rename[w] for w in ns} for v, ns in graph.items()}
            for u, v in [(u, v) for u in old for v in old[u] if u < v]:
                new = {v: set(ns) for v, ns in old.items()}
                internal = max(new) + 1
                new[u].remove(v)
                new[v].remove(u)
                new[u].add(internal)
                new[v].add(internal)
                new[internal] = {u, v, k}
                new[k] = {internal}
                next_graphs.append(new)
        graphs = next_graphs
    return graphs


def graph_component(graph, v, parent, n):
    if v < n:
        return 1 << v
    return sum(graph_component(graph, w, v, n) for w in graph[v] if w != parent)


def graph_path(graph, start, end):
    def visit(v, parent):
        if v == end:
            return (v,)
        for w in graph[v]:
            if w != parent:
                tail = visit(w, v)
                if tail is not None:
                    return (v,) + tail
        return None
    return visit(start, -1)


def delete_from_graph(graph, x):
    new = {v: set(ns) for v, ns in graph.items()}
    parent = next(iter(new[x]))
    left, right = sorted(new[parent] - {x})
    del new[x]
    del new[parent]
    new[left].remove(parent)
    new[right].remove(parent)
    new[left].add(right)
    new[right].add(left)
    return new


def graph_crosscheck():
    seen = set()
    for graph in graph_trees(N):
        splits = {normalize(graph_component(graph, u, v, N))
                  for u in graph for v in graph[u] if u < v}
        t = tuple(sorted(splits - TRIVIAL))
        assert t in TREES and t not in seen
        seen.add(t)
        for i, j in PAIRS:
            path = graph_path(graph, i, j)
            assert bme_coeff(t, i, j) == Fraction(16, 2 ** (len(path) - 2))
            graph_blocks = []
            for pos in range(1, len(path) - 1):
                v = path[pos]
                side = next(iter(graph[v] - {path[pos - 1], path[pos + 1]}))
                graph_blocks.append(graph_component(graph, side, v, N))
            assert tuple(sorted(graph_blocks)) == path_blocks(t, i, j)
        for x in range(N):
            deletion = delete_from_graph(graph, x)
            for i, j in PAIRS:
                if x not in (i, j):
                    expected = Fraction(16, 2 ** (len(graph_path(deletion, i, j)) - 2))
                    assert expected == deletion_coeff(t, x, i, j)
    assert seen == set(TREES)


def certificates(vectors=MIX):
    count = 0
    for ti, t in enumerate(TREES):
        for ui, u in enumerate(TREES):
            if ti == ui:
                continue
            difference = tuple(b - a for a, b in zip(vectors[ti], vectors[ui]))
            norm = sum(abs(v) for v in difference)
            assert norm > 0
            gaps = {s: dot(difference, CUTS[s]) for s in (set(t) | TRIVIAL)}
            assert all(gap >= 0 for gap in gaps.values())
            assert all(gaps[s] == 0 for s in TRIVIAL)
            assert 2 * sum(gaps.values()) >= norm
            count += 1
    return count


def relabel_mask(s, permutation):
    return normalize(sum(1 << permutation[i] for i in range(N) if (s >> i) & 1))


def equivariance():
    index = {t: i for i, t in enumerate(TREES)}
    count = 0
    for p in it.permutations(range(N)):
        coordinates = tuple(6 * p[i] + p[j] for i, j in COORDS)
        for ti, t in enumerate(TREES):
            renamed = tuple(sorted(relabel_mask(s, p) for s in t))
            ui = index[renamed]
            assert all(MIX[ui][coordinate] == MIX[ti][k]
                       for k, coordinate in enumerate(coordinates))
            count += 1
    return count


def write_lean_data():
    """Reproducible data; proofs compare every row with actual definitions."""
    target = ROOT / 'lean' / 'RadiusNonuniqueness' / 'Data.lean'
    rows = []
    for name, values in [('baseTable', BASE), ('mixtureTable', MIX)]:
        rows.append(f'def {name} : Fin 105 → Fin 36 → ℤ :=\n  ![')
        rows.append(',\n    '.join('![' + ', '.join(map(str, row)) + ']' for row in values))
        rows.append(']\n')
    target.write_text('import RadiusNonuniqueness.Defs\n\n'
                      'namespace RadiusNonuniqueness\n\n' + '\n'.join(rows)
                      + '\nend RadiusNonuniqueness\n')


def verify(full=True):
    assert len(NONTRIVIAL) == 25 and len(TREES) == 105
    assert len(set(TREES)) == 105
    graph_crosscheck()
    for t, vector in zip(TREES, MIX):
        for k, (i, j) in enumerate(COORDS):
            assert kleinman_coeff(t, i, j) == vector[k]
        for s in range(1, 32):
            value = dot(vector, CUTS[s])
            if s in t or s in TRIVIAL:
                assert value == 32 * f_value(s)
            else:
                assert value > 32 * f_value(s)
    ti, ui = TREES.index(TSTAR), TREES.index(USTAR)
    base_scores = tuple(dot(v, DVEC) for v in BASE)
    mix_scores = tuple(dot(v, DVEC) for v in MIX)
    assert base_scores[ti] == 282 and min(v for k, v in enumerate(base_scores) if k != ti) == 284
    assert mix_scores[ui] == 1748 and min(v for k, v in enumerate(mix_scores) if k != ui) == 1754
    assert all(DMAT[i][j] >= 1 for i, j in PAIRS)
    assert min(DMAT[i][j] + DMAT[j][k] - DMAT[i][k]
               for i, j, k in it.permutations(range(N), 3)) == 1
    unit_t = tuple(sum(CUTS[s][k] for s in set(TSTAR) | TRIVIAL) for k in range(36))
    unit_u = tuple(sum(CUTS[s][k] for s in set(USTAR) | TRIVIAL) for k in range(36))
    boundary_twice = tuple(a + b for a, b in zip(unit_t, unit_u))
    assert max(abs(a - b) for a, b in zip(unit_t, unit_u)) == 1
    assert dot(MIX[ti], boundary_twice) == dot(MIX[ui], boundary_twice)
    report = {
        'topologies': len(TREES),
        'ordered_pair_cone_certificates': certificates(),
        'bme_ordered_pair_cone_certificates': certificates(BASE),
        'kleinman_coefficients': len(TREES) * len(COORDS),
        'split_consistency_checks': len(TREES) * 31,
        'graph_and_deletion_crosschecks': 'passed',
        'witness_tree_indices': [ti, ui],
        'bme_winner_and_margin': ['141/16', '1/16'],
        'mixture_winner_and_margin': ['437/8', '3/16'],
        'strict_metric_minimum_triangle_slack': 1,
        'radius_upper_bound_boundary': 'passed',
        'permutation_tree_checks': equivariance() if full else 'not requested',
        'lean_compilation_by_this_check': 'not run',
    }
    print(json.dumps(report, indent=2))
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--quick', action='store_true', help='skip all 720 relabellings')
    parser.add_argument('--write-lean-data', action='store_true')
    parser.add_argument('--write-report', action='store_true')
    args = parser.parse_args()
    if args.write_lean_data:
        write_lean_data()
    result = verify(full=not args.quick)
    if args.write_report:
        (ROOT / 'checks' / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
