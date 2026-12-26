#!/usr/bin/env python3
"""Exact checks of routing, graph execution, and the quantitative certificate."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
from random import Random

from cf import component_cf, route_word, solve, topology, validate


def displayed_tree_mixture(data):
    """Independent common-inheritance oracle: enumerate displayed species
    trees, then use their internal-edge MSC quartet formula."""
    parents, order, root, taxa, hybrids = validate(data)
    hs = sorted(hybrids)
    result = [F(0)] * 3
    for bits in product((0, 1), repeat=len(hs)):
        choices = dict(zip(hs, bits))
        weight = F(1)
        selected = []
        for v in order:
            if len(parents[v]) == 2:
                bit = choices[v]
                weight *= hybrids[v] if bit else 1-hybrids[v]
                selected.append(parents[v][bit])
            elif parents[v]:
                selected.append(parents[v][0])
        desc = {v: ({taxa.index(v)} if v in taxa else set()) for v in order}
        by_child = defaultdict(list)
        for u, v, x, i in selected:
            by_child[v].append((u, x))
        internal_x = F(1)
        split = None
        for v in order:
            for u, x in by_child[v]:
                if len(desc[v]) == 2:
                    r = topology(*sorted(desc[v]))
                    assert split is None or split == r
                    split = r
                    internal_x *= x
                desc[u].update(desc[v])
        assert split is not None
        for i in range(3):
            result[i] += weight * (1-2*internal_x/3 if i == split else internal_x/3)
    assert sum(result) == 1
    return tuple(result)


def descendants(edges, start):
    seen = {start}
    while True:
        new = seen | {v for u, v in edges if u in seen}
        if new == seen:
            return seen
        seen = new


def random_network(rng, h):
    # Binary rooted starting tree, then directed reticulation insertions.
    nodes = list(range(4))
    edges = set()
    fresh = 4
    while len(nodes) > 1:
        a, b = rng.sample(nodes, 2)
        nodes.remove(a); nodes.remove(b)
        edges.update(((fresh, a), (fresh, b)))
        nodes.append(fresh)
        fresh += 1
    for _ in range(h):
        while True:
            (u, v), (s, t) = rng.sample(sorted(edges), 2)
            if u not in descendants(edges, t):
                break
        x, y = fresh, fresh+1
        fresh += 2
        edges.remove((u, v)); edges.remove((s, t))
        edges.update(((u, x), (x, v), (s, y), (y, t), (x, y)))
    rows = [{'parent': str(u), 'child': str(v),
             'x': str(rng.choice((F(1, 2), F(2, 3), F(3, 5))))}
            for u, v in sorted(edges)]
    indeg = defaultdict(int)
    for u, v in edges:
        indeg[v] += 1
    hybrids = {str(v): {'gamma': str(rng.choice((F(1, 3), F(2, 5), F(3, 4))))}
               for v, d in indeg.items() if d == 2}
    return {'taxa': list(map(str, range(4))), 'edges': rows, 'hybrids': hybrids}


def main():
    routing = 0
    for gamma, rho, k in product((F(0), F(1, 5), F(1, 2), F(2, 3), F(1)),
                                (F(0), F(1, 7), F(1, 2), F(9, 10), F(1)), range(5)):
        words = list(product((0, 1), repeat=k))
        weights = {w: route_word(gamma, rho, w) for w in words}
        assert sum(weights.values()) == 1 and min(weights.values()) >= 0
        for w in words:
            assert weights[w] == weights[tuple(sorted(w))]
            assert sum(route_word(gamma, rho, w+(b,)) for b in (0, 1)) == weights[w]
            if rho == 0:
                assert weights[w] == gamma**sum(w)*(1-gamma)**(k-sum(w))
            if rho == 1 and k:
                expected = gamma if all(w) else (1-gamma if not any(w) else 0)
                assert weights[w] == expected
        routing += 1

    gaps = 0
    for a, b in product((F(-5, 3), F(-1), F(-1, 10), F(1, 10), F(1), F(5, 3)), repeat=2):
        delta = min(abs(a), abs(b))
        margins = [min(abs(t*a-(1-t)*b), abs(t*a), abs((1-t)*b))
                   for t in (F(1, 3), F(2, 3))]
        assert max(margins) >= delta/3
        gaps += 1

    rng = Random(20261129)
    common = orders = mixtures = 0
    for h in range(6):
        for _ in range(25):
            data = random_network(rng, h)
            one = {v: 1 for v in data['hybrids']}
            actual, _ = component_cf(data, one)
            assert actual == displayed_tree_mixture(data)
            common += 1
            rhos = [{v: r for v in data['hybrids']} for r in (F(0), F(1, 3), F(1))]
            values = []
            for row in rhos:
                value, _ = component_cf(data, row)
                rev, _ = component_cf(data, row, reverse_parent_order=True)
                assert value == rev
                values.append(value)
                orders += 1
            data['mixture'] = [{'weight': str(w), 'rho': {v: str(r) for v, r in row.items()}}
                               for w, row in zip((F(1, 4), F(1, 2), F(1, 4)), rhos)]
            expected = tuple(sum(w*v[i] for w, v in zip((F(1, 4), F(1, 2), F(1, 4)), values))
                             for i in range(3))
            assert tuple(map(F, solve(data)['CF'])) == expected
            mixtures += 1

    sunlet = json.loads(Path(__file__).with_name('sunlet.json').read_text())
    assert solve(sunlet)['CF'] == ['1/6', '1/3', '1/2']
    result = {'status': 'passed', 'routing_parameter_and_length_cases': routing,
              'signed_gap_cases': gaps, 'common_inheritance_displayed_tree_checks': common,
              'parent_edge_processing_order_checks': orders, 'finite_mixture_checks': mixtures,
              'sunlet_CF': ['1/6', '1/3', '1/2'],
              'lean_status': 'source-reviewed draft; not compiled'}
    Path(__file__).with_name('results.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
