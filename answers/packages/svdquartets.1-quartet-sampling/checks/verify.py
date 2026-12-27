#!/usr/bin/env python3
"""Independent exact checks of the actual binary-tree quartet experiment.

No Lean source is parsed or executed. All four-subsets and all configurations are
checked for k=2,3,4; short ordered iid samples are enumerated exactly.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
import json
from pathlib import Path


def clusters(k, config):
    taxa = frozenset(product(range(k), range(3)))
    triples = [frozenset((i, j) for j in range(3)) for i in range(k)]
    cherries = [t - {(i, config[i])} for i, t in enumerate(triples)]
    prefixes = [frozenset((j, r) for j in range(i + 1) for r in range(3)) for i in range(k)]
    h = set(triples + cherries + prefixes) | {frozenset([x]) for x in taxa}
    return taxa, triples, h


def observation(h, q):
    q = frozenset(q)
    out = set()
    for c in h:
        side = q & c
        if len(side) == 2:
            out.add(tuple(sorted((tuple(sorted(side)), tuple(sorted(q - side))))))
    return frozenset(out)


def geometry(k):
    configs = list(product(range(3), repeat=k))
    taxa, triples, _ = clusters(k, configs[0])
    quartets = list(map(frozenset, combinations(sorted(taxa), 4)))
    witness = [{q for q in quartets if t <= q} for t in triples]
    assert all(len(w) == 3 * k - 3 for w in witness)
    assert all(not (witness[i] & witness[j]) for i, j in combinations(range(k), 2))
    signatures = {}
    responses = {q: {} for q in quartets}
    for cfg in configs:
        _, _, h = clusters(k, cfg)
        assert taxa in h and all(frozenset([x]) in h for x in taxa)
        assert all(s for s in h)
        assert all(a <= b or b <= a or not a & b for a in h for b in h)
        for s in h:
            if len(s) > 1:
                assert any(a and b and not a & b and a | b == s for a in h for b in h)
        sig = []
        for q in quartets:
            answer = observation(h, q)
            assert len(answer) == 1, (k, cfg, q, answer)
            key = tuple(cfg[i] for i, w in enumerate(witness) if q in w)
            old = responses[q].setdefault(key, answer)
            assert old == answer, 'an unwitnessed coordinate affected a quartet'
            sig.append(answer)
        signature = tuple(sig)
        assert signature not in signatures, 'two configurations have the same quartet system'
        signatures[signature] = cfg
    for q, values in responses.items():
        if any(q in w for w in witness):
            assert len(set(values.values())) == 3, 'a witnessed coordinate was not identified'
        else:
            assert len(set(values.values())) == 1
    return {'k': k, 'taxa': 3*k, 'configurations': len(configs),
            'quartets': len(quartets), 'hierarchy_and_bridge': 'pass'}, quartets, witness


def samples(k, quartets, witness, max_m):
    n = len(quartets)
    p = Fraction(3*k-3, n)
    hits = [next((i for i, w in enumerate(witness) if q in w), None) for q in quartets]
    rows = []
    for m in range(max_m+1):
        counts = Counter()
        for s in product(hits, repeat=m):
            counts[k-len(set(s)-{None})] += 1
        total = n**m
        mean = sum(Fraction(z*c, total) for z, c in counts.items())
        second = sum(Fraction(z*z*c, total) for z, c in counts.items())
        exact_error = sum(Fraction(c, total)*(1-Fraction(1, 3**z)) for z, c in counts.items())
        mu = k*(1-p)**m
        lower = Fraction(2,3)*mu/(1+mu)
        assert mean == mu
        assert second == mu+k*(k-1)*(1-2*p)**m
        assert second <= mu+mu*mu
        assert exact_error >= lower
        rows.append({'k':k,'m':m,'ordered_samples':total,'mean_missing':str(mu),
                     'optimal_bayes_error':str(exact_error),'proved_lower_bound':str(lower)})
    return rows


def main():
    geometries, rows = [], []
    for k in (2,3,4):
        row, quartets, witness = geometry(k)
        geometries.append(row)
        if k <= 3:
            rows.extend(samples(k, quartets, witness, 4 if k==2 else 2))
    result = {'status':'pass','geometry':geometries,'sampling':rows,
              'scope':'finite sanity checks, not a replacement for the unrestricted Lean proof'}
    path = Path(__file__).with_name('results.json')
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status':'pass','geometries':len(geometries),'sample_experiments':len(rows),
                      'ordered_samples_enumerated':sum(r['ordered_samples'] for r in rows)}))


if __name__ == '__main__':
    main()
