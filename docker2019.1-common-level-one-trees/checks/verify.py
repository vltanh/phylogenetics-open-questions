#!/usr/bin/env python3
"""Independent graph-switching enumeration against the polynomial solver."""
from itertools import product, combinations
from fractions import Fraction
import json, random
from pathlib import Path
from common_tree import parse_network, compile_query, solve, mask, QueryCompiler


def random_network(n, rng):
    edges, leaves, serial = [], {}, 0
    def vertex():
        nonlocal serial
        v = 'v' + str(serial); serial += 1; return v
    def build(taxa):
        if len(taxa) == 1:
            v = vertex(); leaves[v] = taxa[0]; return v
        k = rng.randint(2, min(len(taxa), 5))
        cuts = sorted(rng.sample(range(1, len(taxa)), k-1))
        parts = [taxa[a:b] for a, b in zip([0]+cuts, cuts+[len(taxa)])]
        if k == 2 and rng.random() < 0.35:
            root = vertex()
            for part in parts: edges.append([root, build(part)])
            return root
        p = rng.randrange(k); q = k-1-p
        root, retic = vertex(), vertex()
        side_parts = (parts[:p], parts[p:p+q])
        for side in side_parts:
            prev = root
            for part in side:
                v = vertex(); edges.append([prev, v]); edges.append([v, build(part)]); prev = v
            edges.append([prev, retic])
        edges.append([retic, build(parts[-1])])
        return root
    taxa = [str(i) for i in range(n)]; rng.shuffle(taxa)
    root = build(taxa)
    indeg = {}
    for a, b in edges: indeg[b] = indeg.get(b, 0)+1
    costs = {v: [rng.randint(-2, 5), rng.randint(-2, 5)] for v, d in indeg.items() if d == 2}
    return {'root': root, 'edges': edges, 'leaves': leaves, 'switch_costs': costs}


def canonical_switching(parsed, assignment):
    root, edges, leaves, out, inc = parsed
    children = {v: [] for v in out}
    for a, b in edges:
        if len(inc[b]) == 2 and a != inc[b][assignment[b]]: continue
        children[a].append(b)
    def reduce(v):
        if v in leaves: return leaves[v]
        subtree = [reduce(w) for w in children[v]]
        subtree = [t for t in subtree if t is not None]
        if not subtree: return None
        if len(subtree) == 1: return subtree[0]
        assert len(subtree) == 2
        return tuple(sorted(subtree, key=repr))
    return reduce(root)


def restriction(tree, triple):
    if isinstance(tree, str): return (1 << triple.index(tree)) if tree in triple else 0
    # Independent pair-clade extraction, not the solver's join table.
    def clades(t):
        if isinstance(t, str):
            subset = frozenset([triple.index(t)]) if t in triple else frozenset()
            return subset, [subset]
        a, aa = clades(t[0]); b, bb = clades(t[1]); union = a | b
        return union, aa+bb+[union]
    support, sets = clades(tree)
    code = sum(1 << x for x in support)
    if code < 7: return code
    for pair, code in ((frozenset((0, 1)), 7), (frozenset((0, 2)), 8), (frozenset((1, 2)), 9)):
        if pair in sets: return code
    raise AssertionError('A binary three-taxon tree has a resolved pair.')


def enumerate_network(data, index):
    block, costs, parsed = parse_network(data, index)
    variables = sorted(costs)
    fast = QueryCompiler(block)
    minimum = {}
    checks = 0
    for bits in product((0, 1), repeat=len(variables)):
        assignment = dict(zip(variables, bits))
        tree = canonical_switching(parsed, {v[1]: b for v, b in assignment.items()})
        cost = sum((costs[v][b] for v, b in assignment.items()), Fraction(0))
        minimum[tree] = min(minimum.get(tree, cost), cost)
        for triple in combinations(sorted(data['leaves'].values()), 3):
            support, (v, a, b) = compile_query(block, triple)
            assert (v, a, b) == fast.query(triple)
            assert support == 7
            state = b if assignment.get(v, 0) else a
            assert state == restriction(tree, triple)
            checks += 1
    return minimum, checks


def run():
    rng = random.Random(20190120)
    networks = [random_network(n, rng) for n in range(1, 9) for _ in range(20)]
    comparisons = signatures = 0
    witness = None
    for n in range(1, 9):
        pool = networks[(n-1)*20:n*20]
        cases = [[x] for x in pool]
        cases += [[x, x] for x in pool]
        cases += [[pool[i], pool[(i+1) % 20]] for i in range(20)]
        cases += [[pool[i], pool[(i+3) % 20], pool[(i+7) % 20]] for i in range(10)]
        for group in cases:
            enumerated = []
            for i, net in enumerate(group):
                values, count = enumerate_network(net, i)
                enumerated.append(values); signatures += count
            common = set(enumerated[0])
            for values in enumerated[1:]: common &= values.keys()
            result = solve({'networks': group})
            assert result['compatible'] == bool(common)
            if common:
                best = min(sum((values[t] for values in enumerated), Fraction(0)) for t in common)
                assert result['common_tree_count'] == len(common)
                assert Fraction(result['minimum_total_switch_cost']) == best
                if len(group) == 2 and len(common) >= 4 and n >= 5: witness = {'networks': group}
            else:
                walk = result['obstruction']
                assert walk[0]['u'] == walk[-1]['v']
                assert all(a['v'] == b['u'] for a, b in zip(walk, walk[1:]))
                assert sum(e['parity'] for e in walk) % 2 == 1
            comparisons += 1
    if witness:
        Path(__file__).with_name('example.json').write_text(json.dumps(witness, indent=2)+'\n')
    print(json.dumps({'networks': len(networks), 'intersection_cases': comparisons,
                      'literal_graph_signature_checks': signatures,
                      'verified': ['feasibility', 'exact distinct-tree count',
                                   'signed rational switching-cost minimum', 'odd closed-walk obstruction']}))

if __name__ == '__main__': run()
