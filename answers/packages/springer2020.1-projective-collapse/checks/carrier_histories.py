#!/usr/bin/env python3
"""Exact finite-history challenge of the full-genealogy carrier coupling.

Enumerates all possible pair choices with fixed event times and auxiliary
arrival schedules. The quartet and its path are reconstructed from the full
unrooted graph, independently of the Lean descendant-count recursion.
This checks finite histories, not the continuous MSC measure construction.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path


@dataclass(frozen=True)
class Tree:
    time: F
    name: str = ''
    children: tuple = ()


def leaf(name, time=-3):
    return Tree(F(time), name)


def join(time, a, b):
    assert F(time) > max(a.time, b.time)
    return Tree(F(time), children=(a, b))


def graph_path(tree):
    """Explicit full graph, actual root suppression, independent edge cuts."""
    adj = defaultdict(dict)
    names = {}
    counter = [0]

    def add(t):
        v = counter[0]
        counter[0] += 1
        if not t.children:
            names[v] = t.name
        for child in t.children:
            w = add(child)
            adj[v][w] = adj[w][v] = t.time-child.time
        return v

    root = add(tree)
    assert len(adj[root]) == 2
    a, b = adj[root]
    length = adj[root][a] + adj[root][b]
    del adj[a][root]
    del adj[b][root]
    del adj[root]
    adj[a][b] = adj[b][a] = length
    focal = {'a', 'b', 'c', 'd'}
    found = []
    topology = set()
    for u in adj:
        for v, length in adj[u].items():
            if u >= v:
                continue
            seen = {v}
            todo = [u]
            while todo:
                w = todo.pop()
                if w in seen:
                    continue
                seen.add(w)
                todo.extend(adj[w])
            left = {names[w] for w in seen-{v} if w in names} & focal
            if len(left) == 2:
                pair = left if 'a' in left else focal-left
                topology.add({'b': 0, 'c': 1, 'd': 2}[next(iter(pair-{'a'}))])
                found.append(length)
    assert len(topology) == 1
    assert all(x > 0 for x in found)
    return next(iter(topology)), tuple(sorted(found))


def histories(initial, events, arrivals):
    """All ranked binary pair choices; list positions retain lineage identity."""
    def visit(lineages, step):
        lineages = list(lineages) + list(arrivals.get(step, ()))
        if step == len(events):
            assert len(lineages) == 1
            yield lineages[0]
            return
        for i, j in combinations(range(len(lineages)), 2):
            merged = join(events[step], lineages[i], lineages[j])
            remaining = [x for k, x in enumerate(lineages) if k not in (i, j)]
            yield from visit(remaining+[merged], step+1)
    return visit(initial, 0)


def check_background(name, initial, events, arrivals):
    by_topology = [Counter(), Counter(), Counter()]
    for t in histories(initial, events, arrivals):
        q, signature = graph_path(t)
        by_topology[q][signature] += 1
    assert by_topology[0] == by_topology[1] == by_topology[2], name
    threshold_counts = {}
    for threshold in [F(0), F(1, 4), F(1, 2), F(1), F(2), F(4)]:
        retained = [sum(count for sig, count in d.items() if max(sig) >= threshold)
                    for d in by_topology]
        assert retained[0] == retained[1] == retained[2]
        threshold_counts[str(threshold)] = retained
    return {'name': name, 'histories': sum(sum(d.values()) for d in by_topology),
            'distinct_path_multisets': len(by_topology[0]),
            'threshold_counts': threshold_counts}


def main():
    # Unequal root ages, numbers, and shapes of auxiliary descendant decorations.
    a = join(F(-3, 2), leaf('a'), leaf('a_aux'))
    b = leaf('b')
    c = join(F(-1, 4), leaf('c'), join(F(-1), leaf('c_aux1'), leaf('c_aux2')))
    d = join(F(-1, 2), leaf('d'), leaf('d_aux'))
    e, f = leaf('e'), leaf('f')
    output = [
        check_background('four focal carriers, two auxiliary carriers',
                         [a,b,c,d,e,f], [F(1),F(3,2),F(3),F(4),F(7)], {}),
        check_background('three focal carriers; d and auxiliary arrive after first event',
                         [a,b,c,e], [F(1),F(2),F(3),F(4),F(7)], {1:[d,f]}),
        check_background('three focal carriers; d arrives after second event',
                         [a,b,c,e,f], [F(1),F(2),F(3),F(4),F(7)], {2:[d]}),
    ]
    witnesses = []
    for threshold in [F(0), F(1,2), F(1), F(10), F(100)]:
        # First focal pair forms before the three-carrier cut; then a long
        # unbranched edge survives through all population boundaries.
        ab = join(F(-1), a, b)
        abc = join(threshold+1, ab, c)
        t = join(threshold+3, abc, d)
        q, sig = graph_path(t)
        assert q == 0 and max(sig) > threshold
        witnesses.append({'threshold': str(threshold), 'path': list(map(str,sig))})
    report = {'arithmetic':'exact rational', 'background_cases':output,
              'strict_long_edge_witnesses':witnesses,
              'scope':'finite conditional history enumeration; not a proof of the MSC measure bridge'}
    path = Path(__file__).with_name('carrier_results.json')
    path.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'histories':sum(x['histories'] for x in output),
                      'background_cases':len(output),
                      'strict_witnesses':len(witnesses),'result':'passed'}))


if __name__ == '__main__':
    main()
