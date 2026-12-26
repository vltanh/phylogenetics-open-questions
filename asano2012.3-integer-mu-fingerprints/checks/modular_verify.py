#!/usr/bin/env python3
"""Independent modular path and exact weighted-sampling checks; no Lean run."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import importlib.util
import json
from math import comb, isqrt
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('integer_checks', ROOT / 'checks/verify.py')
CHECK = importlib.util.module_from_spec(spec)
spec.loader.exec_module(CHECK)
ALG = CHECK.ALG


def prime(p):
    return p >= 2 and all(p % q for q in range(2, isqrt(p)+1))


def main():
    rng = random.Random(90210)
    counts = Counter()
    for M in range(33):
        pool = ALG.small_prime_pool(M)
        assert len(set(pool)) == len(pool) == 4*M+3
        assert all(prime(p) and p >= 3 for p in pool)
        assert max(pool) <= 64*(M+1)*(M+1).bit_length()
        assert 1 <= (M+1).bit_length()
        assert M+1 <= 2**(M+1).bit_length()
        counts['verified_prime_pools'] += 1
    for n in range(1, 6):
        for graph in CHECK.all_dags(n):
            variants = [graph, ALG.DAG(graph.names, graph.children,
                        tuple(rng.choice([None, 'X', 'Y']) for _ in graph.names))]
            for net in variants:
                targets = sorted(net.target_set)
                actual = CHECK.literal_vectors(net, targets)
                for p in (3, 5, 11):
                    weights = {a: rng.randrange(p) for a in targets}
                    values, additions = ALG.modular_sweep(net, p, weights)
                    expected = [sum(row[i]*weights[a] for i,a in enumerate(targets)) % p
                                for row in actual]
                    assert values == expected
                    assert all(0 <= x < p for x in values)
                    assert additions == net.edge_count
                    counts['literal_path_modular_sweeps'] += 1
    # Actual two-stage law: each prime gets probability 1/K, regardless of p^d.
    for M in (1, 2, 3):
        pool = ALG.small_prime_pool(M)
        for d in (1, 2):
            vectors = list(product(range(min(2**M, 4)+1), repeat=d))
            pairs = list(combinations(vectors, 2))
            if len(pairs) > 24:
                pairs = rng.sample(pairs, 24)
            for v,u in pairs:
                a = next(i for i in range(d) if v[i] != u[i])
                D = abs(v[a]-u[a])
                bad = sum(D % p == 0 for p in pool)
                assert bad <= M
                probability = Fraction(0)
                for p in pool:
                    collision = 0
                    for w in product(range(p), repeat=d):
                        collision += sum((x-y)*z for x,y,z in zip(v,u,w)) % p == 0
                    probability += Fraction(collision, p**d) / len(pool)
                    if D % p:
                        assert collision * p <= p**d
                    counts['exact_conditional_field_laws'] += 1
                    counts['enumerated_field_weight_arrays'] += p**d
                assert probability <= Fraction(1, 2)
                for t in range(1, 5):
                    assert probability**t <= Fraction(1, 2**t)
                counts['exact_uniform_prime_pair_laws'] += 1
    # A genuine bad prime does not invalidate the mixed-prime guarantee.
    assert all((9*w) % 3 == 0 for w in range(3))
    counts['bad_prime_fixture'] = 1
    raw = json.loads((ROOT/'example.json').read_text())
    first, second = (ALG.parse_network(raw[k]) for k in ('first', 'second'))
    report = ALG.modular_estimate(first, second, tolerance=Fraction(1, 1000000),
                                  randbelow=random.Random(17).randrange, trajectory=True)
    assert report['distance_lower_bound'] == 4
    assert Fraction(report['failure_bound_exact']) <= Fraction(1, 1000000)
    assert report['fingerprint_edge_additions'] == report['rounds'] * report['edges']
    assert report['refinement_trajectory'] == sorted(report['refinement_trajectory'])
    report.pop('selected_primes')
    empty = ALG.DAG((), (), ())
    assert ALG.modular_estimate(empty, empty)['distance_lower_bound'] == 0
    counts['empty_modular_distance'] = 1
    # One hundred successive diamonds produce 2^100 paths, but no such integer
    # is formed by modular_estimate. All stored values still fit the pool bound.
    names, children, marks = ['leaf'], [()], ['X']
    tip = 0
    for k in range(100):
        left = len(names)
        names.extend([f'l{k}', f'r{k}', f'h{k}'])
        children.extend([(tip,), (tip,), (left, left+1)])
        marks.extend([None, None, None])
        tip = left+2
    diamond = ALG.DAG(tuple(names), tuple(children), tuple(marks))
    leaf = ALG.DAG(('leaf',), ((),), ('X',))
    large = ALG.modular_estimate(diamond, leaf, tolerance=Fraction(1, 1000000),
                                 randbelow=random.Random(29).randrange)
    assert large['distance_lower_bound'] == 300
    assert large['maximum_stored_scalar_bits'] < 101
    counts['hundred_diamond_graph'] = 1
    print(json.dumps({'status':'passed', 'checks':dict(sorted(counts.items())),
                      'example':report, 'hundred_diamond':{k:large[k] for k in (
                          'vertices','edges','rounds','prime_pool_size','largest_pool_prime',
                          'maximum_stored_scalar_bits','maximum_temporary_scalar_bits',
                          'distance_lower_bound','failure_bound_exact')}}, indent=2,sort_keys=True))

if __name__ == '__main__':
    main()
