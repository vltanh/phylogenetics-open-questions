#!/usr/bin/env python3
"""Independent exact checks of the full reconstruction research checkpoint.

Exhaust all labelled seven-leaf trees and all unlabelled shapes through eleven
leaves. Add deterministic larger samples to exercise four recursive deletions.
Invalid-input checks include an exhaustive oracle for seven-leaf score-one
cutoffs. No Lean compilation or asymptotic proof is performed here.
"""
from itertools import combinations
from pathlib import Path
from random import Random
import json

from checkpoint_uniqueness import adjacency, fitch, trees
from reconstruct import cutoff_count, reconstruct


def edges(graph):
    return [(a, b) for a in graph for b in graph[a] if a < b]


def split_signature(graph, leaves):
    anchor = min(leaves)
    result = set()
    for a, b in edges(graph):
        todo, seen, side = [a], {b}, set()
        while todo:
            x = todo.pop()
            if x in seen:
                continue
            seen.add(x)
            if x in leaves:
                side.add(x)
            todo.extend(graph[x])
        if anchor in side:
            side = leaves-side
        result.add(frozenset(side))
    return frozenset(result)


def shape_key(graph):
    def rooted(u, parent):
        if len(graph[u]) == 1:
            return '*'
        return '('+''.join(sorted(rooted(v, u) for v in graph[u] if v != parent))+')'
    return min(rooted(u, None) for u in graph if len(graph[u]) == 3)


def shape_levels(maximum):
    current = [{-1: {0, 1, 2}, 0: {-1}, 1: {-1}, 2: {-1}}]
    yield 3, current
    for n in range(4, maximum+1):
        found = {}
        for graph in current:
            new = min(graph)-1
            for a, b in edges(graph):
                out = {u: set(vs) for u, vs in graph.items()}
                out[a].remove(b)
                out[b].remove(a)
                out[a].add(new)
                out[b].add(new)
                out[new] = {a, b, n-1}
                out[n-1] = {new}
                found.setdefault(shape_key(out), out)
        current = list(found.values())
        yield n, current


def word(mask, n):
    return ''.join(str(mask >> a & 1) for a in range(n))


def exercise(graph, n, k, masks, report, permutation=None):
    if permutation is None:
        permutation = list(range(n))
    def remap(u):
        return permutation[u] if 0 <= u < n else u
    expected = {remap(u): {remap(v) for v in vs} for u, vs in graph.items()}
    columns = [word(sum((f >> a & 1) << permutation[a] for a in range(n)), n) for f in masks]
    trace = []
    recovered = reconstruct(columns, k, trace=trace)
    assert split_signature(recovered, set(range(n))) == split_signature(expected, set(range(n)))
    assert len(columns) == cutoff_count(n, k)
    assert len(trace) == k
    assert all(2*b['characters'] <= a['characters'] for a, b in zip(trace, trace[1:]))
    assert all(r['candidate_attachments'] == (0 if r['cutoff'] == 1 else 2*r['leaves']-7)
               for r in trace)
    report['recognized_cutoffs'] += 1
    report['candidate_attachments'] += sum(r['candidate_attachments'] for r in trace)
    report['candidate_membership_scores'] += sum(r['membership_scores'] for r in trace)
    report['max_cutoff'] = max(report['max_cutoff'], k)
    report['max_leaves'] = max(report['max_leaves'], n)


def main():
    report = dict(status='running', labelled_seven_leaf_trees=0, shape_cases=[],
                  recognized_cutoffs=0, candidate_attachments=0, candidate_membership_scores=0,
                  independent_score_evaluations=0, max_cutoff=0, max_leaves=0,
                  oracle_negative_inputs=0, rejected_negative_inputs=0,
                  malformed_inputs=0, coefficient_count_checks=0)
    oracle = set()
    for edge_list in trees(7):
        graph = adjacency(edge_list)
        scores = [fitch(graph, set(range(7)), f) for f in range(128)]
        report['independent_score_evaluations'] += 128
        masks = tuple(f for f, score in enumerate(scores) if score <= 1)
        oracle.add(masks)
        exercise(graph, 7, 1, masks, report)
        report['labelled_seven_leaf_trees'] += 1
    assert len(oracle) == 945
    rng = Random(20261130)
    for n, graphs in shape_levels(15):
        if n < 7 or n in (12, 14):
            continue
        chosen = graphs if n <= 11 else rng.sample(graphs, 4 if n == 13 else 2)
        report['shape_cases'].append(dict(leaves=n, total_shapes=len(graphs), checked_shapes=len(chosen)))
        for graph in chosen:
            scores = [fitch(graph, set(range(n)), f) for f in range(1 << n)]
            report['independent_score_evaluations'] += 1 << n
            permutation = list(range(n))
            rng.shuffle(permutation)
            for k in range(1, (n-5)//2+1):
                masks = [f for f, score in enumerate(scores) if score <= k]
                assert len(masks) == cutoff_count(n, k)
                report['coefficient_count_checks'] += 1
                exercise(graph, n, k, masks, report)
                exercise(graph, n, k, masks, report, permutation)
        print(json.dumps(report['shape_cases'][-1]), flush=True)
    # Every seven-leaf score-one cutoff is in this independently generated oracle.
    # Random complement-closed, correctly sized impostors thus have certified status.
    representatives = list(range(64))
    for _ in range(100):
        sampled = rng.sample(representatives, 12)
        masks = tuple(sorted(sampled+[127 ^ f for f in sampled]))
        if masks in oracle:
            continue
        report['oracle_negative_inputs'] += 1
        try:
            reconstruct([word(f, 7) for f in masks], 1)
        except ValueError:
            report['rejected_negative_inputs'] += 1
        else:
            raise AssertionError('Accepted an alignment excluded by the exhaustive oracle.')
    valid = [word(f, 7) for f in next(iter(oracle))]
    malformed = [valid[:-1], valid+[valid[0]], [valid[0]]+valid[:-1],
                 ['x'+valid[0][1:]]+valid[1:], [valid[0]+'0']+valid[1:]]
    for columns in malformed:
        try:
            reconstruct(columns, 1)
        except ValueError:
            report['malformed_inputs'] += 1
        else:
            raise AssertionError('Accepted malformed input.')
    report.update(status='passed', lean_compiled=False,
                  proves_uniform_theorem=False,
                  formal_status='research checkpoint outside paper and Palomar targets')
    Path(__file__).with_name('reconstruction-verification.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
