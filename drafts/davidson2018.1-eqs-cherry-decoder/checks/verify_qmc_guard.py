#!/usr/bin/env python3
"""Targeted checks for the new QMC projection/graft implementation and cut hook."""
from __future__ import annotations
from itertools import combinations, permutations
from pathlib import Path
import json
import random
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from decoder import decode, TreeQueries, cross_pairs
from qmc_guard import guarded_qmc, project_records, FallbackRequired
from verify import random_tree, path_system


def edge_sides(graph, leaves):
    """Independent literal edge deletion, ignoring internal-vertex names."""
    out = set()
    for a in graph:
        for b in graph[a]:
            stack = [(a, b)]
            side = set()
            while stack:
                v, parent = stack.pop()
                if v in leaves:
                    side.add(v)
                stack.extend((u, v) for u in graph[v] if u != parent)
            out.add(frozenset(side))
    return out


def exact_qmc_cut(taxa, quartets):
    """Tiny-test oracle for the original QMC score G(C)-2B(C)."""
    best = None
    # The first taxon fixes complementary-cut symmetry; both sides are nontrivial.
    for size in range(2, len(taxa) - 1):
        for tail in combinations(taxa[1:], size - 1):
            side = frozenset((taxa[0], *tail))
            good = sum((a in side) != (b in side) for q in quartets for a, b in cross_pairs(q))
            bad = sum((a in side) != (b in side) for a, b, _, _ in quartets)
            bad += sum((c in side) != (d in side) for _, _, c, d in quartets)
            candidate = (good - 2 * bad, tuple(sorted(side)))
            if best is None or candidate > best:
                best = candidate
    assert best is not None
    return best[1]


def run():
    projection_cases = 0
    universe = frozenset(range(6))
    for pair in combinations(range(6), 2):
        left = frozenset(pair)
        x, y = pair
        for q in permutations(range(6), 4):
            actual = project_records([q], universe - left, x)
            image = tuple(x if z == y else z for z in q)
            expected = (image,) if len(set(image)) == 4 else ()
            assert actual == expected
            assert project_records([q], left, 6) == ()
            projection_cases += 1
    rng = random.Random(20261129)
    systems = recoveries = cut_count = 0
    for n in (3, 4, 5, 6, 8, 12, 24, 48, 80):
        for trial in range(3):
            tree = random_tree(n, rng)
            records = path_system(tree, rng)
            if trial == 1:
                records += records[:min(7, len(records))]
            if trial == 2:
                records = [q if rng.randrange(2) else (q[2], q[3], q[0], q[1]) for q in records]
            target = edge_sides(tree, frozenset(range(n)))
            systems += 1
            for reverse in (False, True):
                def forbidden(*args):
                    raise AssertionError('path-covering input reached ordinary QMC oracle')
                result = guarded_qmc(n, records, cut_oracle=forbidden,
                                     reverse_pairs=reverse, keep_trace=True)
                efficient = decode(n, records, reverse_queue=reverse)
                assert efficient.certified
                literal = edge_sides(result.adjacency, frozenset(range(n)))
                efficient_graph = TreeQueries(efficient.components, n).adj
                assert literal == target == edge_sides(efficient_graph, frozenset(range(n)))
                assert result.oracle_calls == 0 and result.guarded_cuts == n - 3
                assert result.displayed_count(records) == len(records)
                assert all(row['mode'] == 'guard' and row['left_records'] == 0 for row in result.trace)
                assert all(2 <= len(row['left']) and 2 <= len(row['right']) for row in result.trace)
                recoveries += 1
                cut_count += result.guarded_cuts
    # All three resolutions on every four-set force genuinely inconsistent nodes.
    fallback_records = []
    for a,b,c,d in combinations(range(6),4):
        fallback_records.extend(((a,b,c,d),(a,c,b,d),(a,d,b,c)))
    calls = []
    def ordinary(taxa, records):
        calls.append((taxa,records))
        return exact_qmc_cut(taxa, records)
    fallback = guarded_qmc(6, fallback_records, cut_oracle=ordinary, keep_trace=True)
    assert calls[0] == (tuple(range(6)), tuple(fallback_records))
    assert fallback.oracle_calls == len(calls) == 3 and fallback.guarded_cuts == 0
    assert fallback.displayed_count(fallback_records) == 15
    assert len(edge_sides(fallback.adjacency, frozenset(range(6)))) == 18
    # The ordinary oracle's no-cut/star outcome is also preserved.
    conflict = [(0,1,2,3),(0,2,1,3),(0,3,1,2)]
    star = guarded_qmc(4, conflict, cut_oracle=lambda taxa, qs: None)
    assert star.oracle_calls == 1 and star.guarded_cuts == 0
    assert sorted(map(len, star.adjacency.values())) == [1,1,1,1,4]
    assert star.displayed_count(conflict) == 0
    try:
        guarded_qmc(4, conflict)
    except FallbackRequired:
        pass
    else:
        raise AssertionError('missing ordinary QMC oracle was silently replaced')
    for bad in ([0], [0,4], [0,1,2,3]):
        try:
            guarded_qmc(4, conflict, cut_oracle=lambda taxa, qs, bad=bad: bad)
        except ValueError:
            pass
        else:
            raise AssertionError('invalid QMC cut was accepted')
    report = {'status':'passed', 'pair_projection_cases':projection_cases,
              'path_covering_systems':systems, 'recoveries_compared_with_literal_tree_and_efficient_decoder':recoveries,
              'guarded_cuts':cut_count, 'max_taxa':80,
              'inconsistent_input_oracle_calls':fallback.oracle_calls,
              'ordinary_star_return_preserved':True, 'missing_and_invalid_oracles_checked':True,
              'lean_check':'run separately with lake build'}
    print(json.dumps(report,indent=2))
    (Path(__file__).with_name('qmc-verification.json')).write_text(json.dumps(report,indent=2)+'\n')
    return report

if __name__ == '__main__':
    run()
