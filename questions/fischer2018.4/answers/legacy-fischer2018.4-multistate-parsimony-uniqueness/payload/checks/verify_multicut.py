#!/usr/bin/env python3
"""Independent checks of the exact edge-multicut representation.

This file never reads Lean. It compares a literal minimum over arbitrary
subsets of graph edges with Fitch, and independently checks the small finite
lemmas used in the new source draft. It does not compile or certify Lean.
"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json

from model import trees, fw, parts
from verify import oriented_splits


def compatible(a, b, full):
    return not (a & ~b) or not (b & ~a) or not (a & b) or (a | b) == full


def cut_partitions(sides, n):
    """Every graph-edge subset, ordered by its actual number of edges."""
    # The two orientations are the same edge: choose the side avoiding taxon 0.
    edges = sorted(a for a in sides if not (a & 1))
    assert len(edges) == 2 * n - 3
    out = []
    for size in range(len(edges) + 1):
        for cuts in combinations(edges, size):
            cells = {}
            for x in range(n):
                pattern = tuple(bool(a & (1 << x)) for a in cuts)
                cells[pattern] = cells.get(pattern, 0) | (1 << x)
            out.append((size, tuple(cells.values())))
    return out


def minimum_cut_score(cuts, states):
    blocks = {}
    for x, state in enumerate(states):
        blocks[state] = blocks.get(state, 0) | (1 << x)
    for size, cells in cuts:
        if all(any(cell & block == cell for block in blocks.values()) for cell in cells):
            return size
    raise AssertionError("Pendant cuts must make every partition feasible")


def main():
    counts = Counter()
    for p, q, r, s, m in product(range(4), repeat=5):
        if (p != q and p != r and q != r and s != p and s != r
                and p != m and q != m and r != m and s != m):
            assert s == q
        counts['four_cell_assignments'] += 1

    full = 31
    twos = [a for a in range(32) if a.bit_count() == 2]
    terminals = {1 << x for x in range(5)} | {full ^ (1 << x) for x in range(5)}
    for a in range(32):
        if a and a != full:
            assert a.bit_count() in (1, 2) or (full ^ a).bit_count() in (1, 2)
        counts['five_side_cases'] += 1
    for a, b in product(twos, repeat=2):
        if a != b and compatible(a, b, full):
            assert not a & b
        counts['five_two_side_pairs'] += 1
    classified = []
    for mask in range(1 << len(twos)):
        selected = {a for i, a in enumerate(twos) if mask & (1 << i)}
        system = terminals | selected | {full ^ a for a in selected}
        assert len(system) == 10 + 2 * len(selected)
        counts['five_rank_cases'] += 1
        if len(system) == 14 and all(compatible(a, b, full) for a, b in product(system, repeat=2)):
            assert len(selected) == 2
            a, b = selected
            assert not a & b
            classified.append(frozenset(system))
    assert len(classified) == 15
    assert set(classified) == {oriented_splits(e, 5) for e in trees(5)}
    counts['five_classified_systems'] = len(classified)

    for n in (4, 5, 6):
        columns = [c for k in range(1, n + 1) for c in parts(n, k)]
        # All observed-state counts are checked, so the score-two reduction
        # cannot pass merely because the input omitted four-state columns.
        for edges in trees(n):
            cuts = cut_partitions(oriented_splits(edges, n), n)
            counts['graph_edge_subsets'] += len(cuts)
            for states in columns:
                score = minimum_cut_score(cuts, states)
                assert score == fw(edges, n, states)
                if score == 2:
                    assert len(set(states)) in (2, 3)
                    counts['score_two_partitions'] += 1
                counts['exact_multicut_fitch_comparisons'] += 1
    report = {
        'status': 'passed',
        'method': 'Independent exhaustive edge-subset minima versus Fitch; no Lean compilation',
        'counts': dict(counts),
        'scope': 'All 123 labelled binary trees on four to six taxa, every observed-state partition; '
                 'all 1024 subsets of five-taxon two-element sides and the four-cell certificate.',
    }
    Path(__file__).with_name('multicut_results.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
