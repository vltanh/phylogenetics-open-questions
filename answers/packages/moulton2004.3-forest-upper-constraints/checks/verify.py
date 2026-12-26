#!/usr/bin/env python3
"""Independent exact checks of the proved reduction and common-partition joins."""
from itertools import combinations
from collections import defaultdict
from solver import (forests, maximal_trees, below, constraints, separates, atomize,
                    join_same_partition, partitions, valid)
import json


def run():
    rows = []
    for n in (2, 3, 4, 5):
        fs, ts = forests(n), maximal_trees(n)
        assert all(valid(f, n) for f in fs)
        direct = demand_checks = atom_checks = joins = leastness = 0
        masks = []
        for f in fs:
            mask = 0
            for index, t in enumerate(ts):
                direct_value = below(f, t)
                demand_value = all(any(separates(s, a, b) for s in t[0][1])
                                   for a, b in constraints(f))
                assert direct_value == demand_value, (n, f, t)
                if direct_value:
                    mask |= 1 << index
                direct += 1
                demand_checks += 1
            masks.append(mask)
        demands = set().union(*(constraints(f) for f in fs))
        for d in demands:
            af = atomize(d, n)
            assert valid(af, n)
            assert sum(b.bit_count() > 1 for b, _ in af) <= 2
            for t in ts:
                assert below(af, t) == any(separates(s, *d) for s in t[0][1])
                atom_checks += 1
        groups = defaultdict(list)
        for i, f in enumerate(fs):
            groups[tuple(b for b, _ in f)].append(i)
        for indexes in groups.values():
            for ii, i in enumerate(indexes):
                for j in indexes[ii:]:
                    join = join_same_partition([fs[i], fs[j]])
                    assert (join is not None) == bool(masks[i] & masks[j])
                    joins += 1
                    if join is not None:
                        assert below(fs[i], join) and below(fs[j], join)
                        # All semilabelled upper forests, not only same-partition ones.
                        if n <= 4:
                            for g in fs:
                                if below(fs[i], g) and below(fs[j], g):
                                    assert below(join, g)
                                    leastness += 1
        star = (((1 << n) - 1, tuple(sorted({min(1 << x, ((1 << n) - 1) ^ (1 << x))
                                            for x in range(n)}))),)
        for p in partitions(list(range(n))):
            if sum(b.bit_count() > 1 for b in p) <= 1:
                assert below(tuple((b, ()) for b in p), star)
        rows.append(dict(n=n, forests=len(fs), maximal_trees=len(ts),
                         demand_checks=demand_checks, atom_checks=atom_checks,
                         join_pairs=joins, leastness_witnesses=leastness))
    print(json.dumps({'status': 'passed', 'checks': rows}, indent=2))

if __name__ == '__main__':
    run()
