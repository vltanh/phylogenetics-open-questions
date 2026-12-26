#!/usr/bin/env python3
"""Independent graph-tree and exact-matrix checks."""
from __future__ import annotations
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import json
import random

import reachable as reduction


def edges(tree):
    return [(a, b) for a in tree for b in tree[a] if a < b]


def component(tree, start, blocked):
    seen, todo = set(), [start]
    while todo:
        a = todo.pop()
        if a in seen:
            continue
        seen.add(a)
        todo.extend(b for b in tree[a] if (a, b) not in blocked)
    return seen


def displays(tree, quartet):
    a, b, c, d = quartet
    for x, y in edges(tree):
        side = component(tree, x, {(x, y), (y, x)})
        if ((a in side and b in side and c not in side and d not in side)
            or (c in side and d in side and a not in side and b not in side)):
            return True
    return False


def trees(n):
    """Every unrooted binary labelled tree, by unique last-leaf deletion."""
    assert n >= 3
    current = [{0: {-1}, 1: {-1}, 2: {-1}, -1: {0, 1, 2}}]
    for leaf in range(3, n):
        new = []
        for tree in current:
            interior = min(tree)-1
            for a, b in edges(tree):
                out = {i: set(ns) for i, ns in tree.items()}
                out[a].remove(b); out[b].remove(a)
                out[a].add(interior); out[b].add(interior)
                out[interior] = {a, b, leaf}; out[leaf] = {interior}
                new.append(out)
        current = new
    return current


def quartet_choices(labels):
    a, b, c, d = labels
    return [(a, b, c, d), (a, c, b, d), (a, d, b, c)]


def actual_pair_witness(q, r):
    labels = set(q) | set(r)
    left, right = next((set(s), set(t)) for s in (q[:2], q[2:])
                       for t in (r[:2], r[2:]) if set(s).isdisjoint(t))
    # Taxa in the checked copy profiles are nonnegative integers.
    assert min(labels) >= 0
    tree = {-1: {-2} | left, -2: {-1} | right}
    for a in left:
        tree[a] = {-1}
    for a in right:
        tree[a] = {-2}
    head, fresh = -2, -3
    for a in sorted(labels-left-right):
        tree[-1].remove(head); tree[head].remove(-1)
        tree[-1].add(fresh); tree[head].add(fresh)
        tree[fresh] = {-1, head, a}; tree[a] = {fresh}
        head, fresh = fresh, fresh-1
    assert set(v for v in tree if len(tree[v]) == 1) == labels
    assert all(len(ns) in (1, 3) for ns in tree.values())
    assert len(edges(tree)) == len(tree)-1
    assert len(component(tree, next(iter(tree)), set())) == len(tree)
    assert displays(tree, q) and displays(tree, r)


def verify_five_taxa(counts):
    five = trees(5)
    assert len(five) == 15
    choices = [quartet_choices(s) for s in combinations(range(5), 4)]
    masks = {q: sum(1 << i for i, t in enumerate(five) if displays(t, q))
             for row in choices for q in row}
    no_instance = [(0, 1, 2, 3), (0, 1, 2, 4), (0, 3, 1, 4)]
    assert reduction.pairwise_ok(no_instance)
    assert not any(all(displays(t, q) for q in no_instance) for t in five)
    counts['five_taxon_trees'] = len(five)
    for pattern in product(range(4), repeat=5):
        profile = [choices[i][value-1] for i, value in enumerate(pattern) if value]
        if not profile:
            continue
        artifact = reduction.build(profile)
        gaps = reduction.replay(profile, artifact)
        counts['thin_five_taxon_profiles'] += 1
        counts['forced_copy_steps'] += len(gaps)
        current = artifact[0]
        exact = reduction.exact_compatible(current)
        assert exact
        for _, x, y, z in artifact[1]:
            current = reduction.update_profile(current, x, y, z)
            after = reduction.exact_compatible(current)
            assert exact or not after
            exact = after
            for q, r in combinations(current, 2):
                actual_pair_witness(q, r)
                counts['actual_pair_tree_witnesses'] += 1
        # Source compatibility is checked by literal edge-induced quartets.
        expected = any(all(displays(t, q) for q in profile) for t in five)
        mask = (1 << len(five))-1
        for q in profile:
            mask &= masks[q]
        assert bool(mask) == expected == exact == reduction.exact_compatible(profile)
        inverse = {v: k for k, v in artifact[3].items()}
        renamed_back = [tuple(inverse[a] for a in q) for q in current]
        assert renamed_back == profile
        counts['compatible_profiles' if expected else 'incompatible_profiles'] += 1


def verify_pair_criterion(counts):
    six = trees(6)
    assert len(six) == 105
    quartets = [q for s in combinations(range(6), 4) for q in quartet_choices(s)]
    masks = {q: sum(1 << i for i, t in enumerate(six) if displays(t, q)) for q in quartets}
    for q, r in combinations(quartets, 2):
        assert reduction.side_separated(q, r) == bool(masks[q] & masks[r])
        counts['quartet_pair_criterion_checks'] += 1
    counts['six_taxon_trees'] = len(six)


def verify_arbitrary_histories(counts):
    rng = random.Random(190515)
    for N in range(5, 36):
        for _ in range(3):
            active, fresh, history = list(range(N)), N, []
            stopping = rng.randrange(4, N)
            while len(active) > stopping:
                x, y = rng.sample(active, 2)
                history.append((tuple(active), x, y, fresh))
                active = sorted((set(active)-{x, y}) | {fresh})
                fresh += 1
            matrix, B, C = reduction.force_history(history, active)
            assert B <= (8*N)**len(history)
            assert all(d.denominator == 1 and 2*B+1 <= d <= 4*B+1 for d in matrix.values())
            initial = list(range(N))
            reduction.check_metric(initial, matrix)
            current = initial
            for expected, x, y, z in history:
                assert tuple(current) == expected
                scores = reduction.q_scores(current, matrix)
                target = tuple(sorted((x, y)))
                assert all(scores[target] < value for pair, value in scores.items() if pair != target)
                current, matrix = reduction.reduce_matrix(current, matrix, x, y, z)
                counts['generic_forced_steps'] += 1
            counts['arbitrary_histories'] += 1


def verify_pendant_algebra(counts):
    rng = random.Random(1776)
    for n in range(5, 17):
        for _ in range(10):
            active = list(range(n))
            matrix = {}
            for i, j in combinations(active, 2):
                matrix[i, j] = matrix[j, i] = F(rng.randrange(-30, 31), rng.randrange(1, 8))
            shifts = {i: F(rng.randrange(-20, 21), rng.randrange(1, 6)) for i in active}
            shifted = {(i, j): d+shifts[i]+shifts[j] for (i, j), d in matrix.items()}
            original_scores = reduction.q_scores(active, matrix)
            shifted_scores = reduction.q_scores(active, shifted)
            for pair in original_scores:
                assert shifted_scores[pair]-original_scores[pair] == -2*sum(shifts.values())
                counts['pendant_score_identities'] += 1
            x, y = rng.sample(active, 2)
            rest, reduced = reduction.reduce_matrix(active, matrix, x, y, n)
            rest2, reduced_shifted = reduction.reduce_matrix(active, shifted, x, y, n)
            assert rest == rest2
            shifts[n] = F(0)
            for (i, j), d in reduced.items():
                assert reduced_shifted[i, j] == d+shifts[i]+shifts[j]
                counts['pendant_reduction_identities'] += 1


def replay_exact(data):
    result = reduction.exact_njmerge(data)
    if not result["compatible"]:
        return False
    labels = result["leaves"]
    clusters = {i: {x} for i, x in enumerate(labels)}
    active = set(clusters)
    for join in result["joins"]:
        x, y, z = (join[k] for k in ("x", "y", "z"))
        assert x != y and {x, y} <= active and z not in clusters
        clusters[z] = clusters[x] | clusters[y]
        active = (active - {x, y}) | {z}
    assert active == {result["root"]} and clusters[result["root"]] == set(labels)
    for a, b, c, d in data["initial_quartets"]:
        assert any(s & {a, b, c, d} in ({a, b}, {c, d}) for s in clusters.values())
    return True


def test_exact(counts):
    rng = random.Random(421)
    six = trees(6)
    rows = [q for s in combinations(range(6), 4) for q in quartet_choices(s)]
    masks = {q: sum(1 << i for i, t in enumerate(six) if displays(t, q)) for q in rows}
    cherry = {(x, y): sum(1 << i for i, tree in enumerate(six) if tree[x] & tree[y])
              for x, y in combinations(range(6), 2)}
    for q, r in combinations(rows, 2):
        assert reduction.exact_compatible([q, r]) == bool(masks[q] & masks[r])
    for size in range(15):
        for _ in range(20):
            profile = rng.sample(rows, size)
            witness = (1 << len(six)) - 1
            for q in profile:
                witness &= masks[q]
            assert reduction.exact_compatible(profile) == bool(witness)
            for (x, y), mask in cherry.items():
                expected = bool(witness & mask)
                assert (reduction.proposal(profile, x, y, 6) is not None) == expected
                counts['exact_cherry_checks'] += 1
            metric = [[abs(i-j) for j in range(6)] for i in range(6)]
            data = dict(initial_labels=list(range(6)), initial_quartets=profile, metric=metric)
            assert replay_exact(data) == bool(witness)
            counts['exact_six_taxon_runs'] += 1
    example = [(0, 1, 2, 3), (0, 1, 2, 4), (0, 3, 1, 4)]
    data = reduction.serializable(example, reduction.build(example))
    assert replay_exact(data)
    result = reduction.exact_njmerge(data)
    assert result['rejected_proposals'] > 0
    counts['example_rejected_proposals'] = result['rejected_proposals']
    counts['example_first_rejection_step'] = next(i for i, (a, b) in
        enumerate(zip(result['joins'], data['history']), 1) if {a["x"], a["y"]} != {b["x"], b["y"]})
    assert counts["example_first_rejection_step"] == len(data["history"])
    current = data["initial_quartets"]
    for join in data["history"][:-1]:
        current = reduction.proposal(current, **join)
        assert current is not None
    assert reduction.proposal(current, **data["history"][-1]) is None
    private = [(i, i+1, i+2, i+3) for i in range(20000)]
    assert reduction.exact_compatible(private)
    assert not reduction.exact_compatible(private + example)
    counts['private_chain_rows'] = len(private)
    n = 10000
    ring = [(2*i, 2*i+1, (2*i+2) % (2*n), (2*i+3) % (2*n)) for i in range(n)]
    assert set(Counter(label for row in ring for label in row).values()) == {2}
    assert reduction.residual(ring) == []
    assert reduction.exact_compatible(ring)
    assert not reduction.exact_compatible(ring + example)
    counts['fixed_mate_cycle_rows'] = len(ring)
    for labels in ([0], [0, 'a'], ['x', 3, '4']):
        data = dict(initial_labels=labels, initial_quartets=[],
                    metric=[[0 for _ in labels] for _ in labels])
        assert replay_exact(data)
    assert reduction.exact_compatible([])


def main():
    counts = Counter()
    test_exact(counts)
    verify_pair_criterion(counts)
    verify_pendant_algebra(counts)
    verify_arbitrary_histories(counts)
    verify_five_taxa(counts)
    print(json.dumps({'status': 'PASS', 'counts': dict(sorted(counts.items()))}, indent=2))


if __name__ == '__main__':
    main()
