#!/usr/bin/env python3
"""Check the graph example, threshold obstructions and rational support calculations."""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import importlib.util
import json
import random

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('quota', ROOT / 'algorithms/consensus.py')
c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)
X = frozenset(range(4))
B = {c.pair(X)} | {c.pair([x]) for x in X}
dep = c.pair([0], [1, 2])
stem = c.pair([1, 2])
D = B | {dep, stem}
DC = D | {c.pair([0, 1, 2])}
DO = D | {c.pair([3], [1, 2])}
trees = [B | {c.pair([0, 1])}, B | {c.pair([1, 2])}]
retic = [c.pair([i], [3]) for i in range(3)]
triples = [B | (set(retic) - {a}) for a in retic]
ballots = [B, D, DC, DO] + trees + triples
assert all(c.compatible(X, f) for f in ballots)


def graph_encoding(arcs, root='r'):
    """Verify the network conditions and obtain strict descendants by vertex deletion."""
    verts = set(arcs) | {v for kids in arcs.values() for v in kids}
    def reach(start, removed=None):
        seen = set()
        todo = [] if start == removed else [start]
        while todo:
            u = todo.pop()
            if u in seen:
                continue
            seen.add(u)
            todo.extend(v for v in arcs.get(u, []) if v != removed)
        return seen
    assert reach(root) == verts
    assert {v for v in verts if not arcs.get(v)} == set(X)
    assert all(len(arcs.get(v, [])) != 1 for v in verts)
    assert all(sum(v in kids for kids in arcs.values()) <= 2 for v in verts)
    # A topological elimination checks acyclicity independently.
    remaining = set(verts)
    while remaining:
        sources = {v for v in remaining if not any(v in arcs.get(u, []) for u in remaining)}
        assert sources
        remaining -= sources
    def paths(start, end):
        if start == end:
            yield (end,)
        else:
            for v in arcs.get(start, []):
                for p in paths(v, end):
                    yield (start,) + p

    used = set()
    for start, end in product(verts, repeat=2):
        for p, q in combinations(paths(start, end), 2):
            if set(p[1:-1]) & set(q[1:-1]):
                continue
            cycle = set(zip(p, p[1:])) | set(zip(q, q[1:]))
            assert not used & cycle
            used |= cycle
    output = set()
    for u in verts:
        desc = reach(u) & set(X)
        strict = desc - reach(root, u)
        output.add(c.pair(strict, desc - strict))
    assert len(output) == len(verts) and c.compatible(X, output)
    return output


graphs = [
    {'r': ['u', 'h', 3], 'u': [0, 'h'], 'h': [1, 2]},
    {'r': ['v', 3], 'v': ['u', 'h'], 'u': [0, 'h'], 'h': [1, 2]},
    {'r': ['u', 'v'], 'u': [0, 'h'], 'v': [3, 'h'], 'h': [1, 2]},
    {'r': [0, 1, 2, 3]},
]
assert [graph_encoding(g) for g in graphs] == [D, DC, DO, B]
assert len({frozenset(f) for f in [D, DC, DO, B]}) == 4
raw, support = c.select([D, DC, DO, B], [Q(1, 4)] * 4, Q(3, 4), Q(2, 3))
assert support[dep] == support[stem] == Q(3, 4)
assert dep in raw and stem not in raw and not c.compatible(X, raw)
assert c.complete(raw) == raw | {stem}
assert c.prune(raw) == raw - {dep}

grid = [Q(i, 12) for i in range(12)]
sharp = 0
for p, q in product(grid, repeat=2):
    if p < Q(1, 2):
        F, _ = c.select(trees, [Q(1, 2)] * 2, p, q)
    elif q < Q(2, 3):
        F, _ = c.select(triples, [Q(1, 3)] * 3, p, q)
    elif p > q:
        r = (p+q)/2
        F, _ = c.select([D, B], [r, 1-r], p, q)
    else:
        continue
    assert not c.compatible(X, F), (p, q)
    sharp += 1

rng = random.Random(20261129)
profile_checks = 0
extremal_checks = 0
for _ in range(180):
    sampled = [rng.choice(ballots) for j in range(rng.randint(1, 8))]
    nums = [rng.randrange(7) for f in sampled]
    if not sum(nums):
        nums[0] = 1
    weights = [Q(v, sum(nums)) for v in nums]
    for p, q in product([Q(1, 2), Q(2, 3), Q(3, 4), Q(11, 12)],
                        [Q(2, 3), Q(3, 4), Q(5, 6), Q(11, 12)]):
        F, _ = c.select(sampled, weights, p, q)
        plus, minus = c.complete(F), c.prune(F)
        assert c.compatible(X, plus) and c.compatible(X, minus)
        if p <= q:
            assert c.compatible(X, F)
        assert c.complete(plus) == plus and c.prune(minus) == minus
        # Check the claimed greatest valid subsystem against every deletion.
        optional = list(F - B)
        for mask in range(1 << len(optional)):
            H = B | {v for i, v in enumerate(optional) if mask >> i & 1}
            if c.compatible(X, H):
                assert H <= minus
            extremal_checks += 1
        # Check least valid supersystem against all supersets inside union of ballots.
        universe = set().union(*sampled)
        optional_add = list(universe - F)
        for mask in range(1 << len(optional_add)):
            H = F | {v for i, v in enumerate(optional_add) if mask >> i & 1}
            if c.compatible(X, H):
                assert plus <= H
            extremal_checks += 1
        profile_checks += 1

example = {'taxa': sorted(X), 'profiles': [c.encode(f) for f in [D, DC, DO, B]],
           'weights': ['1/4'] * 4, 'p': '3/4', 'q': '2/3'}
assert example == json.loads((ROOT / 'algorithms/example.json').read_text())
for add, drop in [(1, 1), ('1/2', '1/3'), (0, 3)]:
    out = c.evaluate(example, add, drop)
    expected = c.complete(raw) if Q(add) <= Q(drop) else c.prune(raw)
    assert out['optimal_repair'] == c.encode(expected)
    assert Q(out['minimum_cost']) == min(Q(add), Q(drop))
    assert out['repairable'] and out['repair_theorem_applies']
    assert not (out['raw_compatible'] or out['uniform_fixed_size_valid'] or
                out['raw_universally_valid'])
crossing = {'taxa': sorted(X), 'profiles': [c.encode(f) for f in trees], 'p': '1/4'}
assert 'optimal_repair' not in c.evaluate(crossing)
for data in [dict(example, p='1'), dict(example, weights=['1', '0']),
             dict(example, weights=['-1', '0', '0', '2']),
             dict(example, profiles=[c.encode(raw)]), dict(example, profiles=[])]:
    try:
        c.evaluate(data)
    except ValueError:
        pass
    else:
        raise AssertionError('Invalid data accepted')

record = {'distinct_graph_encodings': len(graphs), 'invalid_quota_witnesses': sharp,
          'weighted_profile_quota_checks': profile_checks,
          'enumerated_repair_comparisons': extremal_checks,
          'seed': 20261129}
assert record == json.loads((ROOT / 'checks/results.json').read_text())
print(json.dumps(record))
