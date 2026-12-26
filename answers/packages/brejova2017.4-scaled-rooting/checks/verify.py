#!/usr/bin/env python3
"""Independent exact geometric checks; never invokes Lean or an LP package."""

from fractions import Fraction as F
from itertools import product
import importlib.util
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('scaled_reconcile', ROOT / 'tools/reconcile.py')
alg = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = alg
spec.loader.exec_module(alg)


def rooted_graph(tree, chart, position):
    """Independent edge subdivision and graph orientation for the checker."""
    adj = {u: dict(vs) for u, vs in tree.adj.items()}
    if chart.v is None:
        root = chart.u
    else:
        root = '@check-root'
        while root in adj:
            root += '@'
        a, b = chart.u, chart.v
        length = adj[a].pop(b)
        adj[b].pop(a)
        adj[root] = {a: position, b: length - position}
        adj[a][root] = position
        adj[b][root] = length - position
    parent = {root: None}
    children = {u: [] for u in adj}
    order = [root]
    for u in order:
        for v, w in adj[u].items():
            if v != parent[u]:
                parent[v] = u
                children[u].append((v, w))
                order.append(v)
    return root, adj, parent, children, order


def bottom_up(gene, species, mapping, gc, sc, x, y, alpha):
    """2017-style reconciliation: map upward from EVERY child, compare points.

    Uses actual vertices, edges and a stem. It does not use the all-pair criterion,
    the linear cell equations, Gaussian elimination or Fourier--Motzkin.
    """
    gq, ga, gp, children, order = rooted_graph(gene, gc, x)
    sr, sa, sp, _, _ = rooted_graph(species, sc, y)

    def ascend(point, amount):
        assert amount >= 0
        kind = point[0]
        if amount == 0:
            return point
        if kind == 'stem':
            return ('stem', point[1] + amount)
        if kind == 'edge':
            _, p, u, offset = point
            if amount < offset:
                return ('edge', p, u, offset - amount)
            return ascend(('vertex', p), amount - offset)
        u = point[1]
        while amount:
            p = sp[u]
            if p is None:
                return ('stem', amount)
            length = sa[u][p]
            if amount < length:
                return ('edge', p, u, length - amount)
            amount -= length
            u = p
        return ('vertex', u)

    image = {}
    for u in reversed(order):
        if u in gene.labels:
            image[u] = ('vertex', mapping[u])
        else:
            candidates = [ascend(image[v], alpha * w) for v, w in children[u]]
            if any(p != candidates[0] for p in candidates[1:]):
                return False
            image[u] = candidates[0]
    return True


def criterion(gene, mapping, gd, sd, gc, sc, x, y, alpha):
    leaves = sorted(gene.labels)
    offsets = []
    for a in leaves:
        ga, gs = gc.profile(gd, a)
        sb, ss = sc.profile(sd, mapping[a])
        offsets.append(alpha * (ga + gs * x) - (sb + ss * y))
    if len(set(offsets)) != 1:
        return False
    return all(sd[mapping[a]][mapping[b]] <= alpha * gd[a][b]
               for a in leaves for b in leaves)


def positions(chart):
    return [F(0)] if chart.v is None else [chart.length / 3, chart.length / 2,
                                         2 * chart.length / 3]


def star(prefix, lengths, root=False):
    center = prefix + 'q'
    labels = {prefix + str(i): prefix.upper() + str(i) for i in range(len(lengths))}
    data = {'edges': [[center, v, str(w)] for v, w in zip(labels, lengths)],
            'leaves': labels}
    if root:
        data['root'] = center
    return data


def quartet(prefix, root=False):
    data = {'edges': [[prefix+'u', prefix+'0', '1'],
                      [prefix+'u', prefix+'1', '2'],
                      [prefix+'u', prefix+'v', '3/2'],
                      [prefix+'v', prefix+'2', '1/2'],
                      [prefix+'v', prefix+'3', '2']],
            'leaves': {prefix+str(i): prefix.upper()+str(i) for i in range(4)}}
    if root:
        data['root'] = prefix+'u'
    return data


def check_case(data, counts, dense=False):
    g, s, mapping, gd, sd, dilation = alg.prepare(data)
    _, _, _, _, cells, _ = alg.solve(data)
    by_pair = {(c['gene_chart'], c['species_chart']): c for c in cells}
    counts['input_instances'] += 1
    for c in cells:
        alpha, z, y = c['witness']
        assert bottom_up(g, s, mapping, c['gene_chart'], c['species_chart'], z / alpha, y, alpha)
        counts['constructed_witnesses'] += 1
        # Check every finite scale endpoint and a rational interior/exterior point.
        lo, lop, hi, hip = c['scale_interval']
        scales = {F(1), F(2), alg.interval_pick(c['scale_interval'])}
        if lo is not None:
            scales.update([lo, lo - 1, lo + 1])
        if hi is not None:
            scales.update([hi, hi - 1, hi + 1])
        for a in scales:
            expected = (lo is None or a > lo or (a == lo and not lop)) and (
                hi is None or a < hi or (a == hi and not hip))
            constraints = [(row[1:], rhs - row[0] * a, strict)
                           for row, rhs, strict in c['inequalities']]
            point = alg.rational_witness(alg.simplify(constraints), 2)
            assert (point is not None) == expected
            if point is not None:
                z, y = point
                assert a > 0 and bottom_up(g, s, mapping, c['gene_chart'], c['species_chart'],
                                           z / a, y, a)
            counts['scale_projection_probes'] += 1
    scales = [alg.frac(data['scale'])] if 'scale' in data else [F(1, 2), F(1), F(3, 2), F(2), F(3)]
    for gc in g.charts():
        for sc in s.charts():
            cell = by_pair.get((gc, sc))
            xs = positions(gc) if dense else positions(gc)[:1]
            ys = positions(sc) if dense else positions(sc)[:1]
            for x, y, a in product(xs, ys, scales):
                geometric = bottom_up(g, s, mapping, gc, sc, x, y, a)
                algebraic = criterion(g, mapping, gd, sd, gc, sc, x, y, a)
                encoded = cell is not None and alg.holds(cell['inequalities'], [a, a*x, y])
                assert geometric == algebraic == encoded, (data, gc, sc, x, y, a)
                counts['geometric_criterion_cell_comparisons'] += 1


def fixed_root_cases(counts):
    gene = {'edges': [['a', 'q', '2'], ['q', 'b', '2']],
            'leaves': {'a': 'A', 'b': 'B'}, 'root': 'q'}
    species = {'edges': [['a', 'm', '1'], ['m', 'b', '1'], ['m', 'n', '1'], ['n', 'u', '1']],
               'leaves': {'a': 'A', 'b': 'B', 'u': 'unsampled'}}
    data = {'gene': gene, 'species': species, 'leaf_map': {'A': 'A', 'B': 'B'}, 'scale': '1'}
    check_case(data, counts, True)
    _, _, _, _, cells, _ = alg.solve(data)
    vertices = {c['species_chart'].u for c in cells if c['species_chart'].v is None}
    edges = {(c['species_chart'].u, c['species_chart'].v)
             for c in cells if c['species_chart'].v is not None}
    assert vertices == {'m', 'n'}
    assert edges == {('m', 'n'), ('n', 'u')}
    g, host, mapping, _, _, _ = alg.solve(data)
    by_root = {c['species_chart'].u: c for c in cells if c['species_chart'].v is None}
    assert alg.construct_mapping(g, host, mapping, by_root['m'])['leaf_height_offset'] == '1'
    assert alg.construct_mapping(g, host, mapping, by_root['n'])['leaf_height_offset'] == '0'
    distal_cell = next(c for c in cells if c['species_chart'].u == 'n' and c['species_chart'].v == 'u')
    assert F(alg.construct_mapping(g, host, mapping, distal_cell)['leaf_height_offset']) < 0

    free = dict(data, gene={'edges': gene['edges'], 'leaves': gene['leaves']})
    check_case(free, counts, True)
    assert any(c['gene_chart'] == alg.Chart('q', None, F(0)) for c in alg.solve(free)[4])

    # A high-degree fixed gene root remains feasible on a one-point species slice.
    high = star('x', (2, 2, 2, 2, 2, 2), True)
    host = star('y', (1, 1, 1, 1, 1, 1), False)
    data = {'gene': high, 'species': host,
            'leaf_map': dict(zip(high['leaves'].values(), host['leaves'].values())), 'scale': '1'}
    check_case(data, counts, True)
    _, _, _, _, cells, _ = alg.solve(data)
    assert len(cells) == 1 and cells[0]['species_chart'].v is None


def main():
    counts = {k: 0 for k in ['input_instances', 'constructed_witnesses',
                             'scale_projection_probes', 'geometric_criterion_cell_comparisons']}
    for filename in ['two_edges.json', 'duplicated_missing.json']:
        check_case(json.loads((ROOT / 'examples' / filename).read_text()), counts, True)
    # All 27 maps include injective, duplicated and missing-species configurations.
    # Two unequal-height patterns rule out a false ultrametricity assumption.
    for lengths in [(1, 1, 1), (1, 2, 3), (F(1, 2), 1, F(3, 2))]:
        for gr, sr in [(False, False), (True, False), (False, True), (True, True)]:
            gene, species = star('g', lengths, gr), star('s', (1, 2, 1), sr)
            for targets in product(species['leaves'].values(), repeat=3):
                data = {'gene': gene, 'species': species,
                        'leaf_map': dict(zip(gene['leaves'].values(), targets))}
                check_case(data, counts)
    # Different topology, higher-degree species root, root-on-vertex solutions.
    for g in [quartet('g'), quartet('g', True), star('g', (1, 1, 2, 2, 3))]:
        for s in [quartet('s'), quartet('s', True), star('s', (2, 1, 3, 2))]:
            labels = list(s['leaves'].values())
            for shift in range(4):
                mu = {a: labels[(i + shift) % 4] for i, a in enumerate(g['leaves'].values())}
                check_case({'gene': g, 'species': s, 'leaf_map': mu}, counts, True)
    # Singleton gene (already rooted), repeated labels and fixed scale.
    singleton = {'gene': {'edges': [], 'leaves': {'g': 'copy'}},
                 'species': star('s', (1, 2, 3)), 'leaf_map': {'copy': 'S1'}}
    check_case(singleton, counts, True)
    single_species = {'gene': star('g', (1, 1, 1), True),
                      'species': {'edges': [], 'leaves': {'s': 'S'}},
                      'leaf_map': {'G0': 'S', 'G1': 'S', 'G2': 'S'}}
    check_case(single_species, counts, True)
    two = json.loads((ROOT / 'examples/two_edges.json').read_text())
    for scale in ['1/2', '1', '3/2', '2', '10']:
        two['scale'] = scale
        # A length-two gene edge can cover a length-three species edge iff alpha>=3/2.
        solved = alg.solve(two)
        assert bool(solved[4]) == (F(scale) >= F(3, 2))
    # A root-distance offset by itself does not imply ancestor preservation.
    bad = {'gene': {'edges': [['q','u','2'],['q','c','3'],['u','a','1'],['u','b','1']],
                    'leaves': {'a':'a','b':'b','c':'c'}, 'root':'q'},
           'species': star('s', (3,3,3), True),
           'leaf_map': {'a':'S0','b':'S1','c':'S2'}, 'scale':'1'}
    assert not alg.solve(bad)[4]
    fixed_root_cases(counts)
    counts['special_cases'] = ['two-leaf boundary alpha=3/2', 'singleton gene and species',
                               'repeated labels', 'missing species', 'polytomies',
                               'fixed roots', 'fixed scale', 'offset-only false positive',
                               'degree-two vertices and unsampled branches']
    counts['arithmetic'] = 'fractions.Fraction throughout'
    (ROOT / 'checks/results.json').write_text(json.dumps(counts, indent=2) + '\n')
    print(json.dumps(counts, indent=2))


if __name__ == '__main__':
    main()
