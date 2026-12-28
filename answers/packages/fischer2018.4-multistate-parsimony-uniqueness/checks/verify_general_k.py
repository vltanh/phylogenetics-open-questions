#!/usr/bin/env python3
"""Independent bounded checks for the Partial general-k checkpoint.

Uses literal graph trees and Fitch, not Lean or the checkpoint's formulas as
a score evaluator. These checks do not establish a uniform theorem or Lean
elaboration. NumPy products below sum small exact integers, and their integer
values are checked before converting; large alphabet evaluations use Python
integers throughout.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, prod
from pathlib import Path
import json
import random

import numpy as np
from model import trees, parts, fw


@lru_cache(None)
def stirling(k, s):
    if k == s == 0:
        return 1
    if k <= 0 or s <= 0 or s > k:
        return 0
    return stirling(k - 1, s - 1) + s * stirling(k - 1, s)


def falling(r, s):
    return prod(range(r - s + 1, r + 1)) if 0 <= s <= r else 0


def loss_constant(k):
    return sum((k - j) * stirling(k, j) for j in range(1, k))


def prufer_tree(code, n):
    degree = [1] * n
    for v in code:
        degree[v] += 1
    edges = []
    for v in code:
        u = next(i for i in range(n) if degree[i] == 1)
        edges.append((u, v))
        degree[u] -= 1
        degree[v] -= 1
    leaves = [i for i in range(n) if degree[i] == 1]
    edges.append(tuple(leaves))
    return edges


def main():
    counts = Counter()
    # Quotients of mutation components can be arbitrary trees, not just
    # binary phylogenetic trees. Test every labelled tree on 2..6 vertices.
    for vertices in range(2, 7):
        partitions = [p for s in range(1, vertices + 1) for p in parts(vertices, s)]
        for code in product(range(vertices), repeat=vertices - 2):
            edges = prufer_tree(code, vertices)
            observed = Counter()
            for p in partitions:
                if all(p[u] != p[v] for u, v in edges):
                    observed[len(set(p))] += 1
            for s in range(1, vertices + 1):
                assert observed[s] == stirling(vertices - 1, s - 1)
                counts['quotient_tree_state_counts'] += 1
            counts['labelled_quotient_trees'] += 1

    rng = random.Random(20261129)
    spectra = []
    dna_counterexample = None
    for n in (4, 5, 6, 7):
        tt = trees(n)
        columns = [p for s in range(1, n + 1) for p in parts(n, s)]
        sizes = np.array([len(set(p)) for p in columns], dtype=np.int16)
        scores = np.array([[fw(e, n, p) for p in columns] for e in tt], dtype=np.int16)
        counts['graph_trees_scored'] += len(tt)
        counts['fitch_partition_evaluations'] += scores.size
        assert np.all(sizes[None, :] <= scores + 1)
        if n <= 6:
            source_ids = list(range(len(tt)))
        else:
            fixed = {0, len(tt) // 2, len(tt) - 1}
            source_ids = sorted(fixed | set(rng.sample([i for i in range(len(tt)) if i not in fixed], 29)))
        pair_mask = np.ones((len(source_ids), len(tt)), dtype=bool)
        for row, i in enumerate(source_ids):
            pair_mask[row, i] = False
        pair_count = int(pair_mask.sum())
        counts['distinct_ordered_graph_pairs'] += pair_count

        for k in range(2, n + 1):
            coefficients = {}
            H = comb(2 * n - 3, k)
            for s in range(1, n + 1):
                choose_columns = sizes == s
                indicators = scores[:, choose_columns] == k
                per_tree_count = indicators.sum(axis=1)
                assert np.all(per_tree_count <= H * stirling(k, s - 1))
                counts['source_spectrum_bounds'] += len(tt)
                if not indicators.any():
                    continue
                raw = indicators[source_ids].astype(float) @ (scores[:, choose_columns].T.astype(float) - k)
                assert np.all(raw == np.rint(raw))
                coefficients[s] = raw.astype(np.int64)
                assert np.all(coefficients[s] >= -H * max(0, k - s + 1) * stirling(k, s - 1))
                counts['coefficient_loss_bounds'] += pair_count

            minimum_gaps = {}
            for r in (3, 4, 5, 6, 10):
                gaps = np.zeros(pair_mask.shape, dtype=np.int64)
                for s, values in coefficients.items():
                    gaps += falling(r, s) * values
                off = gaps[pair_mask]
                minimum_gaps[str(r)] = {'min': int(off.min()), 'max': int(off.max())}
                counts['labelled_spectrum_evaluations'] += pair_count
                if n <= k + 1:
                    assert not np.any(off)
                if n == k + 2:
                    assert np.all(off <= 0)
                    if r >= k:
                        assert np.all(off <= -falling(r, k))
                if n == 6 and k == 3 and r == 4:
                    row, col = np.unravel_index(np.argmin(gaps), gaps.shape)
                    assert gaps[row, col] < 0
                    dna_counterexample = {
                        'n': n, 'k': k, 'r': r,
                        'source_edges': tt[source_ids[row]], 'competitor_edges': tt[col],
                        'falling_factorial_coefficients': {str(s): int(v[row, col]) for s, v in coefficients.items()},
                        'labelled_gap': int(gaps[row, col]),
                        'note': 'Outside the original binary k<n/4 conjecture range; shows an alphabet condition is needed for n=k+3.'}

            entry = {'n': n, 'k': k, 'source_trees': len(source_ids), 'target_trees': len(tt),
                     'distinct_ordered_pairs': pair_count, 'gaps_at_small_alphabets': minimum_gaps}
            if n >= k + 3:
                g = comb(n - 4, k - 1)
                a = loss_constant(k)
                R = k + 1 + (H * a) // g
                assert np.all(coefficients[k + 1][pair_mask] >= g)
                counts['positive_leading_coefficient_checks'] += pair_count
                assert g * (R - k) > H * a
                assert H * k <= g * (2 * n - 3) * comb(2 * k + 2, k - 1)
                # Exact large-integer arithmetic at and above the threshold.
                selections = {(0, 1), (len(source_ids) - 1, 0)}
                selections |= {(rng.randrange(len(source_ids)), rng.randrange(len(tt))) for _ in range(24)}
                for row, col in selections:
                    if not pair_mask[row, col]:
                        continue
                    for r in (R, R + 1):
                        gap = sum(int(v[row, col]) * falling(r, s) for s, v in coefficients.items())
                        lower = falling(r, k) * (g * (r - k) - H * a)
                        sharper = g * falling(r, k + 1) - H * sum(
                            (k - s + 1) * stirling(k, s - 1) * falling(r, s) for s in range(2, k + 1))
                        assert gap >= sharper >= lower > 0
                        counts['exact_threshold_gap_checks'] += 1
                entry.update({'H': H, 'g': g, 'a_k': a, 'sufficient_alphabet_R': R,
                              'minimum_leading_coefficient': int(coefficients[k + 1][pair_mask].min())})
            if n == k + 2:
                assert all(np.all(v[pair_mask] <= 0) for v in coefficients.values())
                assert np.all(coefficients[k][pair_mask] <= -1)
                counts['sharp_boundary_coefficient_checks'] += pair_count
            spectra.append(entry)
        print(f'checked n={n}: {len(tt)} trees, {len(source_ids)} source rows', flush=True)

    report = {
        'status': 'passed',
        'research_status': 'Partial: complete mathematical argument, new concrete Lean derivation and priority review outstanding',
        'method': 'Independent graph/Fitch spectra and exhaustive labelled quotient-tree colour partitions; no Lean compilation',
        'scope': 'All ordered tree pairs on four through six taxa; all 945 seven-taxon trees scored and 32 deterministic source trees compared with all targets; every observed-state partition.',
        'counts': dict(counts),
        'loss_constants': {str(k): loss_constant(k) for k in range(2, 9)},
        'spectra': spectra,
        'dna_counterexample': dna_counterexample,
    }
    Path(__file__).with_name('general_k_results.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'status': report['status'], 'counts': report['counts'], 'dna_counterexample': dna_counterexample}, indent=2))


if __name__ == '__main__':
    main()
