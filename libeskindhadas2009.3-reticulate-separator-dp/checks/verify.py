#!/usr/bin/env python3
"""Exact source-model and elimination checks; never invokes Lean."""
import copy
from itertools import permutations, product
import json
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'solver'))
from reticulate_dp import Instance, State, solve, improve_host_dates


def all_paths(data):
    """Independent acyclic path enumeration, not solver BFS distances."""
    edges = [tuple(e) for e in data['host_edges']]
    out = {v: [] for v in data['host_times']}
    for i, (a, b) in enumerate(edges):
        out[a].append(i)
    paths = {}
    for a in out:
        stack = [(a, ())]
        while stack:
            b, path = stack.pop()
            paths.setdefault((a, b), []).append(path)
            for e in out[b]:
                stack.append((edges[e][1], path + (e,)))
    return edges, out, paths


def reference_score(data, assignment, prepared):
    """Literal Section 3.1 formula, using enumerated paths and permutations."""
    edges, out, paths = prepared
    ht = data['host_times']
    children = data['parasite_children']
    c, d, s, l = data['costs']
    def follows(e, f):
        return e == f or (edges[e][1], edges[f][0]) in paths
    def loss(e, t, f):
        if t < ht[edges[e][1]] and e == f:
            return 0
        routes = paths.get((edges[e][1], edges[f][0]))
        if not routes:
            return None
        return min(map(len, routes)) + (t != ht[edges[e][1]])
    total = 0
    for v, cs in children.items():
        e, t = assignment[v].edge, assignment[v].time
        u, z = edges[e]
        lo, hi = data['parasite_windows'][v]
        if not lo <= t <= hi or not ht[u] < t <= ht[z]:
            return None
        if not cs:
            if data['tip_map'][v] != z or t != ht[z] or out[z]:
                return None
            continue
        if any(assignment[q].time <= t for q in cs):
            return None
        endpoint = t == ht[z]
        if endpoint:
            if data.get('endpoint_policy', 'degree') == 'divergence' and len(out[z]) < 2:
                return None
            if not any(all(follows(f, assignment[q].edge) for f, q in zip(firsts, cs))
                       for firsts in permutations(out[z], len(cs))):
                return None
            total += l * (len(out[z]) - len(cs))
        elif not any(follows(e, assignment[q].edge) for q in cs):
            return None
        for q in cs:
            f = assignment[q].edge
            if endpoint or follows(e, f):
                count = loss(e, t, f)
                if count is None:
                    return None
                total += (c if endpoint else d) + l * count
            else:
                choices = [loss(g, t, f) for g, (a, b) in enumerate(edges)
                           if ht[a] < t <= ht[b] and follows(g, f)]
                choices = [x for x in choices if x is not None]
                if not choices:
                    return None
                total += d + s + l * min(choices)
    return total


def check_case(data, orders, counters):
    instance = Instance(data)
    prepared = all_paths(data)
    best = None
    for values in product(*(instance.domains[v] for v in instance.nodes)):
        assignment = dict(zip(instance.nodes, values))
        expected = reference_score(data, assignment, prepared)
        actual = instance.score(assignment)
        assert (actual[0] if actual else None) == expected
        counters['global_associations_enumerated'] += 1
        if expected is not None and (best is None or expected < best):
            best = expected
    for strategy in ['min_fill', 'reticulations_last']:
        result = solve(instance, strategy=strategy)
        assert result['cost'] == best
        if strategy == 'reticulations_last':
            r = len(instance.reticulation_vertices)
            d = max(map(len, instance.children.values()), default=0)
            assert result['stats']['max_bucket_variables'] <= r + d + 1
        counters['elimination_runs'] += 1
    for order in orders:
        result = solve(instance, order=order)
        assert result['cost'] == best
        counters['elimination_runs'] += 1
    counters['instances'] += 1
    return best


def main():
    base = json.loads((ROOT / 'solver/example.json').read_text())
    counters = {'instances': 0, 'global_associations_enumerated': 0, 'elimination_runs': 0}
    rng = random.Random(200903)
    nodes = list(base['parasite_children'])
    orders = [nodes, list(reversed(nodes))]
    for _ in range(4):
        order = nodes.copy()
        rng.shuffle(order)
        orders.append(order)
    assert check_case(base, orders, counters) == 3
    for _ in range(18):
        data = copy.deepcopy(base)
        data['costs'] = [rng.randrange(4) for _ in range(4)]
        data['endpoint_policy'] = rng.choice(['degree', 'divergence'])
        for v in ('root', 'left', 'right', 'reticulation'):
            lo, hi = data['parasite_windows'][v]
            if rng.randrange(2):
                t = rng.randrange(lo, hi + 1)
                data['parasite_windows'][v] = [t, t]
        check_case(data, orders[:2], counters)
    # A required host switch at an interior duplication.
    switches = {
      'host_times': {'stem': 1, 'a': 2, 'x': 8, 'y': 8},
      'host_edges': [['stem', 'a'], ['a', 'x'], ['a', 'y']],
      'parasite_children': {'root': ['x', 'y'], 'x': [], 'y': []},
      'parasite_windows': {'root': [3, 3], 'x': [8, 8], 'y': [8, 8]},
      'tip_map': {'x': 'x', 'y': 'y'}, 'costs': [0, 1, 1, 1]}
    assert check_case(switches, list(permutations(switches['parasite_children'])), counters) == 3
    # Empty time domain and strict parasite edge timing must return infeasible.
    infeasible = copy.deepcopy(base)
    infeasible['parasite_windows']['root'] = [10, 10]
    assert check_case(infeasible, [], counters) is None
    endpoint = copy.deepcopy(base)
    endpoint['parasite_children'] = {'event': ['tip_x'], 'tip_x': []}
    endpoint['parasite_windows'] = {'event': [6, 6], 'tip_x': [9, 9]}
    endpoint['tip_map'] = {'tip_x': 'x'}
    assert check_case(endpoint, [], counters) == 0
    endpoint['endpoint_policy'] = 'divergence'
    assert check_case(endpoint, [], counters) is None
    infeasible = copy.deepcopy(base)
    infeasible['parasite_windows']['reticulation'] = [9, 9]
    assert check_case(infeasible, [], counters) is None
    # The same reticulation appears in two local factors as one variable.
    factors = Instance(base).compile_factors()
    assert sum('reticulation' in f.scope for f in factors) == 3
    # Source scoring convention: admissible distinct first routes need not
    # jointly attain independently shortest distances. Record both witnesses.
    # This fixture checks the distinction instead of silently changing scores.
    detour = {
      'host_times': {'stem': 1, 'v': 2, 'a': 3, 'b': 3, 'c': 4, 'd': 4,
                     'x': 5, 'y': 5, 'u': 7, 'w': 7},
      'host_edges': [['stem','v'],['v','a'],['v','b'],['a','x'],['a','y'],
                     ['b','c'],['c','d'],['d','x'],['d','y'],['x','u'],['y','w']],
      'parasite_children': {'p':['q','r'],'q':[],'r':[]},
      'parasite_windows': {'p':[2,2],'q':[7,7],'r':[7,7]},
      'tip_map': {'q':'u','r':'w'}, 'costs':[0,0,0,1]}
    # Fix strictly increasing dates on the length-three detour.
    detour['host_times'].update({'d':5,'x':6,'y':6,'u':8,'w':8})
    detour['host_times'].update({'aux_b':8,'aux_c':8})
    detour['host_edges'].extend([['b','aux_b'],['c','aux_c']])
    detour['parasite_windows'].update({'q':[8,8],'r':[8,8]})
    assert check_case(detour, [], counters) == 4
    detour_result = solve(Instance(detour))
    cert = detour_result['event_certificate']['p']
    firsts = list(cert['distinct_first_edges'].values())
    assert len(set(firsts)) == 2
    assert sum(len(p)-1 for p in cert['branch_routes'].values()) == 6
    assert sum(x['losses'] for x in cert['children'].values()) == 4
    search_case = copy.deepcopy(base)
    search_case['host_times'].update({'b':5, 'c':4})
    search_case['parasite_windows'].update({'root':[2,2], 'left':[4,4],
                                         'right':[5,5], 'reticulation':[7,7]})
    assert check_case(search_case, [], counters) == 11
    search = improve_host_dates(search_case, 4)
    assert search['reconstruction']['cost'] == 3
    assert search['strict_improvements'] == [{'swap':['c','b'], 'before':11, 'after':3}]
    final_case = copy.deepcopy(search_case)
    final_case['host_times'] = search['host_times']
    assert check_case(final_case, [], counters) == 3
    counters.update({'example_optimum': 3, 'switch_example_optimum': 3,
                     'detour_source_score': 4, 'detour_branch_route_losses': 6,
                     'host_date_search_checked': True,
                     'host_date_search_improvement': [11, 3],
                     'lean_compilation': 'not run', 'kernel_check': 'not run'})
    (ROOT / 'checks/results.json').write_text(json.dumps(counters, indent=2) + '\n')
    (ROOT / 'solver/example-output.json').write_text(json.dumps(solve(Instance(base)), indent=2) + '\n')
    print(json.dumps(counters, indent=2))


if __name__ == '__main__':
    main()
