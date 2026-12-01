#!/usr/bin/env python3
"""Independent graph and brute-force checks of the weighted noisy decoder."""
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from decoder import TreeQueries
from robust_decoder import decode_weighted
from verify import all_trees, displayed, endpoints, path_system, random_tree, same_tree


def literal_vertex_pollution(tree, rows, weights):
    """Evaluate BadAt directly from the three leaf-branch colors at each vertex."""
    result = {}
    for vertex in (v for v in tree if v < 0):
        colors = {}
        for color, neighbor in enumerate(tree[vertex]):
            pending = [(neighbor, vertex)]
            while pending:
                v, parent = pending.pop()
                if v >= 0:
                    colors[v] = color
                else:
                    pending.extend((u, v) for u in tree[v] if u != parent)
        value = Fraction(0)
        for (a, b, c, d), weight in zip(rows, weights):
            placements = [(a, c, b, d), (a, d, b, c), (b, c, a, d), (b, d, a, c)]
            if any(len({colors[x], colors[y], colors[z]}) == 3 and colors[z] == colors[t]
                   for x, y, z, t in placements):
                value += weight
        result[vertex] = value
    return result


def slow_reference(n, records, weights, reverse):
    """Recompute every pair score from all records after every merge."""
    active = set(range(n))
    size = [1] * n
    rows = list(zip(records, weights))
    merges = []
    scores = []
    while len(active) > 3:
        candidates = []
        for a, b in combinations(sorted(active), 2):
            score = sum((w for q, w in rows
                         if ((a in q[:2] and b in q[2:])
                             or (b in q[:2] and a in q[2:]))), Fraction(0))
            candidates.append((score, -(a * n + b) if reverse else a * n + b, a, b))
        score, _, a, b = min(candidates)
        scores.append(score)
        keep, drop = (a, b) if size[a] >= size[b] else (b, a)
        size[keep] += size[drop]
        merges.append((keep, drop))
        active.remove(drop)
        image = [(tuple(keep if x == drop else x for x in q), w) for q, w in rows]
        rows = [(q, w) for q, w in image if len(set(q)) == 4]
    return merges, scores


def run():
    rng = random.Random(20261130)
    systems = recovered = 0
    for n in range(4, 8):
        for tree in all_trees(n):
            clean = path_system(tree, rng)
            count = max(1, n // 2)
            noise = [tuple(rng.sample(range(n), 4)) for _ in range(count)]
            rows = clean + noise
            weights = [Fraction(1)] * len(clean) + [Fraction(1, 2 * count)] * count
            # Clean mass at every original internal path is at least one;
            # arbitrary contamination has total mass exactly one half.
            assert sum(weights[len(clean):]) == Fraction(1, 2)
            for reverse in (False, True):
                result = decode_weighted(n, rows, weights, reverse_ties=reverse)
                same_tree(tree, result, n)
                assert result.disagreement_weight == sum(
                    (w for q, w in zip(rows, weights) if not displayed(tree, q)), Fraction(0))
                assert result.record_moves <= 4 * len(rows) * (n.bit_length() - 1)
                recovered += 1
            systems += 1

    # Larger systems: exact path-covering signal with arbitrary distributed noise.
    for n in [8, 12, 20, 40, 64]:
        tree = random_tree(n, rng)
        clean = path_system(tree, rng)
        noise = [tuple(rng.sample(range(n), 4)) for _ in range(n)]
        rows = clean + noise
        weights = [Fraction(1)] * len(clean) + [Fraction(1, 2 * n)] * n
        for reverse in (False, True):
            result = decode_weighted(n, rows, weights, reverse_ties=reverse)
            query = TreeQueries(result.components, n)
            assert all(query.displays(q) for q in clean)
            for _ in range(200):
                q = tuple(rng.sample(range(n), 4))
                assert query.displays(q) == displayed(tree, q)
            recovered += 1
        systems += 1

    # Local vertex pollution is strictly more permissive than total pollution.
    # Choose path records with pairwise disjoint internal endpoint pairs, then
    # change their resolutions. Each bad record pollutes exactly its two true
    # endpoints, so every vertex sees at most 3/4 although total noise exceeds 1.
    local_cases = 0
    local_decodings = 0
    for n in [6, 7, 8, 12, 20, 32]:
        trees = all_trees(6) if n == 6 else [random_tree(n, rng) for _ in range(8)]
        for tree in trees:
            clean = path_system(tree, rng)
            used = set()
            noise = []
            pollution = {v: Fraction(0) for v in tree if v < 0}
            for q in clean:
                vertices = endpoints(tree, q)
                if used.isdisjoint(vertices):
                    used.update(vertices)
                    a, b, c, d = q
                    bad = (a, c, b, d)
                    assert not displayed(tree, bad)
                    noise.append(bad)
                    for v in vertices:
                        pollution[v] += Fraction(3, 4)
            assert len(noise) >= 2 and max(pollution.values()) < 1
            assert Fraction(3, 4) * len(noise) > 1
            rows = clean + noise
            weights = [Fraction(1)] * len(clean) + [Fraction(3, 4)] * len(noise)
            observed_pollution = literal_vertex_pollution(tree, rows, weights)
            assert observed_pollution == pollution
            assert max(observed_pollution.values()) == Fraction(3, 4)
            for reverse in (False, True):
                result = decode_weighted(n, rows, weights, reverse_ties=reverse)
                query = TreeQueries(result.components, n)
                assert all(query.displays(q) for q in clean)
                assert all(not query.displays(q) for q in noise)
                assert result.disagreement_weight == Fraction(3, 4) * len(noise)
                local_decodings += 1
            local_cases += 1

    # The heap and incremental updates are also checked without any tree-model
    # promise, against a structurally different full-score recomputation.
    differential = 0
    for n in range(4, 13):
        for _ in range(12):
            rows = [tuple(rng.sample(range(n), 4)) for _ in range(3 * n)]
            weights = [Fraction(rng.randrange(8), rng.randrange(1, 11)) for _ in rows]
            for reverse in (False, True):
                result = decode_weighted(n, rows, weights, reverse_ties=reverse)
                merges, scores = slow_reference(n, rows, weights, reverse)
                assert result.merges == merges
                assert result.selected_good_support == scores
                query = TreeQueries(result.components, n)
                assert result.disagreement_weight == sum(
                    (w for q, w in zip(rows, weights) if not query.displays(q)), Fraction(0))
                differential += 1

    # Equality cannot guarantee recovery: identical observations have two
    # possible clean quartets, each with signal and contamination mass one.
    truth = (0, 2, 1, 3)
    observations = [truth, (0, 1, 2, 3)]
    boundary = decode_weighted(4, observations, [1, 1])
    assert not TreeQueries(boundary.components, 4).displays(truth)
    assert boundary.disagreement_weight == 1
    assert decode_weighted(3, []).disagreement_weight == 0
    assert decode_weighted(4, [(0, 1, 2, 3)], ['1/7']).disagreement_weight == 0
    assert decode_weighted(4, [(0, 1, 2, 3)], [0]).total_weight == 0
    for weights in [[-1], [0.1], ['1/0'], ['NaN'], [True], []]:
        try:
            decode_weighted(4, [(0, 1, 2, 3)], weights)
        except ValueError:
            pass
        else:
            raise AssertionError(f'invalid weights accepted: {weights}')
    for n, q in [(3, (0, 1, 2, 3)), (4, (0, 1, 1, 3)), (4, (False, 1, 2, 3))]:
        try:
            decode_weighted(n, [q])
        except ValueError:
            pass
        else:
            raise AssertionError('invalid labels accepted')
    report = {'noisy_systems': systems, 'exact_recoveries': recovered,
              'local_pollution_cases_beyond_total_bound': local_cases,
              'local_pollution_exact_recoveries': local_decodings,
              'heap_vs_full_recomputation': differential, 'max_taxa': 64,
              'sharp_equality_counterexample': True, 'rational_input_validation': True}
    print(json.dumps(report, indent=2))
    return report


if __name__ == '__main__':
    run()
