"""Exact flow, alignment realizability, and exhaustive synthetic checks."""
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, log2
from pathlib import Path
from random import Random
import json
import sys


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from consensus import consensus, ensemble_tables, minors, objective, orient, screen_labels


def exhaustive(u, e):
    return max(objective(u, e, x) for x in product(*(range(len(r)) for r in u)))


def from_minors(delta, first_row, first_column):
    return tuple(tuple(first_row[b] + first_column[a] - first_row[0]
                       + sum(delta[i][j] for i in range(a) for j in range(b))
                       for b in range(len(first_row)))
                 for a in range(len(first_column)))


def valid_alignment(labels, width, *, anchor=False):
    columns = []
    # Display all unchosen prefixes, then the common motif, then all
    # unchosen suffixes. Every remaining displayed column is a singleton.
    for i, a in enumerate(labels):
        columns.extend(((i, j),) for j in range(a * width))
    count = len(labels)
    columns.extend(tuple((i, a * width + t) for i, a in enumerate(labels))
                   + (((count, t),) if anchor else ()) for t in range(width))
    for i, a in enumerate(labels):
        columns.extend(((i, j),) for j in range((a + 1) * width, 2 * width))
    lookup = {residue: index for index, col in enumerate(columns) for residue in col}
    rows = tuple(tuple(lookup[i, j] for j in range(2*width)) for i in range(count))
    return rows + (tuple(lookup[count, t] for t in range(width)),) if anchor else rows


def antiferro_alignment_ensemble(n, graph, width):
    d = ceil(log2(n))
    alts = []
    for i, j in graph:
        vectors = dict(zip((v for v in range(n) if v != j), range(1, n), strict=True))
        for mask in range(2**d):
            labels = [((vectors[v] & mask).bit_count() % 2 if v != j else
                       1 - (vectors[i] & mask).bit_count() % 2) for v in range(n)]
            col = valid_alignment(labels, width, anchor=True)
            assert all(all(a < b for a, b in zip(row, row[1:])) for row in col)
            alts.append((F(1, len(graph) * 2**d), col))
    return alts


def main():
    rng = Random(212)
    exact, bounds, ordered = 0, 0, 0
    for n in (2, 3, 4, 5, 6):
        for _ in range(40):
            dims = tuple(rng.randint(1, 4) for _ in range(n))
            unary = tuple(tuple(F(rng.randint(-8, 8), 3) for _ in range(d)) for d in dims)
            tables = {(i, j): tuple(tuple(F(rng.randint(-8, 8), 5) for _ in range(dims[j]))
                                    for _ in range(dims[i]))
                      for i, j in combinations(range(n), 2) if rng.random() < .78}
            value = exhaustive(unary, tables)
            labels, lo, hi, _ = consensus(unary, tables)
            assert objective(unary, tables, labels) == lo == hi == value
            exact += 1
            labels, lo, hi, _ = consensus(unary, tables, max_fixed=0)
            assert lo <= value <= hi
            assert objective(unary, tables, labels) == lo
            bounds += 1

            # Mixed row orientations, but each table admits a common sign.
            flips = tuple(rng.choice([False, True]) for _ in dims)
            ordered_tables = {}
            for i, j in tables:
                delta = tuple(tuple(rng.randint(0, 3) for _ in range(dims[j]-1))
                              for _ in range(dims[i]-1))
                rows = tuple(rng.randint(-3, 3) for _ in range(dims[j]))
                cols = tuple(rng.randint(-3, 3) for _ in range(dims[i]))
                table = from_minors(delta, rows, cols)
                assert minors(table) == delta
                if flips[i]:
                    table = table[::-1]
                if flips[j]:
                    table = tuple(row[::-1] for row in table)
                ordered_tables[i, j] = table
            flags, bad = orient(unary, ordered_tables)
            assert not bad
            labels, lo, hi, cover = consensus(unary, ordered_tables)
            assert not cover
            assert lo == hi == exhaustive(unary, ordered_tables)
            assert lo == objective(unary, ordered_tables, labels)
            ordered += 1

    hardness = 0
    for n in range(2, 5):
        edges = tuple(combinations(range(n), 2))
        for presence in product((False, True), repeat=len(edges)):
            chosen = tuple(e for e, use in zip(edges, presence, strict=True) if use)
            if not chosen:
                continue
            weighted = antiferro_alignment_ensemble(n, chosen, 3)
            tables = ensemble_tables(((0, 3),) * n + ((0,),), 3, weighted)
            for x in product((0, 1), repeat=n):
                count = sum(x[i] != x[j] for i, j in chosen)
                expected = F(3, 4) * (len(edges)-1) + F(3 * count, 2*len(chosen)) + F(3*n, 2)
                assert objective(((0, 0),) * n + ((0,),), tables, x + (0,)) == expected
                hardness += 1

    # Missing local motifs are arbitrary allowed placements with zero pair score.
    candidates = ((None, 0, 2), (None, 0, 2))
    weights = [(F(1), valid_alignment((0, 1), 2))]
    evidence = ensemble_tables(candidates, 2, weights, pair_penalty=F(1, 3))
    unary = ((0, F(-1, 2), F(-2)), (0, F(-1), F(-1, 3)))
    labels, low, high, _ = consensus(unary, evidence)
    assert low == high == exhaustive(unary, evidence)
    assert labels == (1, 2)
    # Both candidate windows may be functions of the same background draw.
    calibration = 0
    for q, priors, alpha in product((F(1, 13), F(1, 9), F(1, 4)),
                                     ((F(1, 2), F(1, 2)), (F(1, 3), F(2, 3))),
                                     (F(1, 10), F(1, 4), F(2, 3))):
        ratios = (F(1, 1) / q, F(0))
        false_probability = q * bool(screen_labels((ratios[0], ratios[0]), priors, alpha))
        false_probability += (1 - q) * bool(screen_labels((ratios[1], ratios[1]), priors, alpha))
        assert false_probability <= alpha
        calibration += 1
    print(json.dumps({"exact_random_objectives": exact, "certified_relaxations": bounds,
                      "common_orientation_exact": ordered,
                      "coherent_alignment_hardness_assignments": hardness,
                      "motif_noise_fixture_value": str(low), "null_screening_checks": calibration}, indent=2))


if __name__ == "__main__":
    main()
