#!/usr/bin/env python3
"""Independent exhaustive checks of normalization, optimality and enumeration.

Finite checks supplement the proof draft; they do not check Lean elaboration.
"""
import itertools
import json
import random
from pathlib import Path
from solve import Instance, normalize, minimum, enumerate_maps, supports, episode_cost


def is_ancestor(par, a, b):
    while b != -1:
        if a == b:
            return True
        b = par[b]
    return False


def literal_maps(inst):
    m, n = len(inst.gene_parent), len(inst.species_parent)
    for f in itertools.product(range(n), repeat=m):
        if not all(is_ancestor(inst.species_parent, inst.upper[d], f[d])
                   and is_ancestor(inst.species_parent, f[d], inst.lower[d])
                   for d in range(m)):
            continue
        if all(p < 0 or is_ancestor(inst.species_parent, f[p], f[d])
               for d, p in enumerate(inst.gene_parent)):
            yield f


def literal_cost(inst, f):
    """For each site, count same-site events on every complete ancestor path."""
    best = [0] * len(inst.species_parent)
    for d in range(len(f)):
        count = 0
        p = d
        while p != -1:
            count += int(f[p] == f[d])
            p = inst.gene_parent[p]
        best[f[d]] = max(best[f[d]], count)
    return sum(best)


def check(inst, report):
    maps = tuple(literal_maps(inst))
    report['literal_maps'] += len(maps)
    normalized = normalize(inst)
    if normalized is None:
        assert not maps
        assert minimum(inst) is None
        assert not list(enumerate_maps(inst))
        report['infeasible_instances'] += 1
        return
    assert tuple(literal_maps(normalized)) == maps
    par = inst.gene_parent
    for d, p in enumerate(par):
        if p >= 0:
            assert is_ancestor(inst.species_parent, normalized.lower[p], normalized.lower[d])
            assert is_ancestor(inst.species_parent, normalized.upper[p], normalized.upper[d])
    cost = {f: literal_cost(inst, f) for f in maps}
    assert all(episode_cost(inst, f) == c for f, c in cost.items())
    best = min(cost.values())
    solved = minimum(inst)
    assert solved[0] == best and solved[1] in maps
    assert cost[solved[1]] == best
    for budget in sorted({best, best + 1}):
        expected = sorted(f for f, c in cost.items() if c <= budget)
        stats = {}
        got = []
        delays = []
        before = 0
        for f in enumerate_maps(inst, budget, stats):
            got.append(f)
            delays.append(stats['oracle_calls'] - before)
            before = stats['oracle_calls']
        delays.append(stats['oracle_calls'] - before)
        bound = 1 + 2 * len(par) * len(inst.species_parent)
        assert max(delays) <= bound, (inst, budget, delays, bound)
        assert got == expected
        report['budget_checks'] += 1
        report['enumerated_maps'] += len(got)
        assert supports(inst, budget) == [sorted({f[d] for f in expected}) for d in range(len(par))]
        report['support_checks'] += len(par)
    for p in {(), tuple(maps[0][:len(par)//2]), tuple(maps[-1][:len(par)//2])}:
        restricted = normalize(inst, p)
        target = tuple(f for f in maps if f[:len(p)] == p)
        assert target == (() if restricted is None else tuple(literal_maps(restricted)))
        report['prefix_checks'] += 1


def main():
    rng = random.Random(20261129)
    report = dict(instances=0, literal_maps=0, infeasible_instances=0,
                  budget_checks=0, enumerated_maps=0, support_checks=0, prefix_checks=0)
    # Arbitrary interval inputs, including nonmonotone and infeasible ones.
    for _ in range(900):
        n, m = rng.randint(1, 5), rng.randint(0, 5)
        sp = (-1,) + tuple(rng.randrange(i) for i in range(1, n))
        gp = tuple(rng.randrange(-1, i) for i in range(m))
        lows = tuple(rng.randrange(n) for _ in range(m))
        highs = tuple(rng.choice([a for a in range(n) if is_ancestor(sp, a, d)]) for d in lows)
        inst = Instance(sp, gp, lows, highs)
        check(inst, report)
        report['instances'] += 1
    # Complete interval assignments on a 3-node species chain and two-node
    # gene forest with either one parent edge or independent roots.
    sp = (-1, 0, 1)
    intervals = [(l, u) for l in range(3) for u in range(l + 1)]
    for gp in [(-1, -1), (-1, 0)]:
        for domains in itertools.product(intervals, repeat=2):
            inst = Instance(sp, gp, tuple(x[0] for x in domains), tuple(x[1] for x in domains))
            check(inst, report)
            report['instances'] += 1
    # Arbitrarily many outputs already with two required sites.
    sharp = []
    for q in range(9):
        inst = Instance((-1, 0, 1), (-1,) * (q + 2),
                        (0, 2) + (2,) * q, (0, 2) + (0,) * q)
        got = list(enumerate_maps(inst))
        assert len(got) == 2**q
        assert all(literal_cost(inst, f) == 2 for f in got)
        assert all(supports(inst)[d] == [0, 2] for d in range(2, q + 2))
        sharp.append({'free_events': q, 'minimum': 2, 'optimal_maps': len(got)})
    report['sharp_output_family'] = sharp
    report['lean_compiled'] = False
    report['kernel_or_comparator_run'] = False
    report['result'] = 'pass'
    Path(__file__).with_name('verification.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
