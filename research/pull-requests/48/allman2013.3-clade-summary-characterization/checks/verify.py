#!/usr/bin/env python3
"""Independent exact checks. This does not invoke Lean, Lake, or a compiler."""

from functools import lru_cache
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import clade_star as implementation


@lru_cache(None)
def all_trees(mask):
    if mask & (mask - 1) == 0:
        return (str(mask.bit_length() - 1),)
    first = mask & -mask
    answer = []
    part = (mask - 1) & mask
    while part:
        other = mask ^ part
        if part & first and other:
            answer.extend((left, right) for left in all_trees(part) for right in all_trees(other))
        part = (part - 1) & mask
    return tuple(answer)


def independent_features(tree):
    """Root-to-leaf bit paths, independent of cross-child pair assignment."""
    paths = {}
    clades = set()

    def descend(node, path):
        if isinstance(node, str):
            assert node not in paths
            paths[node] = path
            leaves = frozenset([node])
        else:
            leaves = descend(node[0], path + (0,)) | descend(node[1], path + (1,))
        clades.add(leaves)
        return leaves

    taxa = descend(tree, ())
    depths = {}
    for a, b in combinations(sorted(taxa), 2):
        depth = 0
        for x, y in zip(paths[a], paths[b]):
            if x != y:
                break
            depth += 1
        depths[a, b] = depth
        assert depth + 1 == sum(a in C and b in C for C in clades)
    return taxa, clades, depths


def rank_rational(rows):
    """Exact rational row echelon rank, with no numerical threshold."""
    rows = [list(map(Fraction, row)) for row in rows]
    rank = 0
    for column in range(len(rows[0])):
        pivot = next((k for k in range(rank, len(rows)) if rows[k][column]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        scale = rows[rank][column]
        rows[rank] = [v / scale for v in rows[rank]]
        for k in range(rank + 1, len(rows)):
            if rows[k][column]:
                scale = rows[k][column]
                rows[k] = [v - scale * p for v, p in zip(rows[k], rows[rank])]
        rank += 1
        if rank == len(rows):
            return rank
    return rank


def check_tree_bridge_and_reconstruction():
    total = 0
    reconstructed = 0
    for n in range(2, 8):
        for tree in all_trees((1 << n) - 1):
            taxa, clades, depths = independent_features(tree)
            actual_leaves, actual_clades, actual_depths = implementation.inspect_tree(tree)
            assert set(actual_leaves) == taxa
            assert set(actual_clades) | {frozenset([x]) for x in taxa} == clades
            assert actual_depths == depths
            assert all(0 <= d <= n - 2 for d in depths.values())
            total += 1
            if n <= 6:
                summary = implementation.summarize([tree], include_hinges=True)
                order = summary["taxa"]
                for k in range(n - 1):
                    numbering = [int(j == k) for j in range(n - 1)]
                    matrix = implementation.distance_matrix(summary, numbering)
                    for i, j in combinations(range(n), 2):
                        assert matrix[i][j] == 2 * int(depths[tuple(sorted((order[i], order[j])))] == k)
                reconstructed += 1
    return {"literal_binary_trees": total, "all_numbering_basis_reconstructions": reconstructed}


def check_witnesses():
    count = 0
    for n in range(4, 26):
        for d in range(n - 3):
            positive, negative = implementation.witness(n, d)
            p = implementation.summarize(positive, True)
            q = implementation.summarize(negative, True)
            assert p["clades"] == q["clades"]
            assert p["taxa"] == q["taxa"] == sorted(map(str, range(n)))
            for trees, expected in ((positive, [d + 2, d, d]), (negative, [d + 1, d, d + 1])):
                assert [independent_features(t)[2]["0", "1"] for t in trees] == expected
            hp = next(r["values"] for r in p["hinge_moments"] if r["pair"] == ["0", "1"])
            hq = next(r["values"] for r in q["hinge_moments"] if r["pair"] == ["0", "1"])
            assert [Fraction(x) - Fraction(y) for x, y in zip(hp, hq)] == [
                Fraction(int(j == d), 3) for j in range(n - 3)
            ]
            a = [n * n - k * k for k in range(n - 1)]
            mp, mq = implementation.distance_matrix(p, a), implementation.distance_matrix(q, a)
            i, j = p["taxa"].index("0"), p["taxa"].index("1")
            assert mp[i][j] - mq[i][j] == Fraction(2, 3) * (a[d] - 2 * a[d + 1] + a[d + 2])
            count += 1
    return {"all_depth_six_tree_witnesses": count}


def check_information_ranks():
    result = []
    for n in range(4, 7):
        trees = all_trees((1 << n) - 1)
        features = [independent_features(t) for t in trees]
        candidates = [frozenset(str(i) for i in range(n) if mask & (1 << i))
                      for mask in range(1, (1 << n) - 1) if 1 < mask.bit_count()]
        rows = [[1] * len(trees)] + [[int(C in f[1]) for f in features] for C in candidates]
        base_rank = rank_rational(rows)
        rows += [[int(f[2]["0", "1"] == d) for f in features] for d in range(n - 1)]
        augmented_rank = rank_rational(rows)
        assert augmented_rank - base_rank == n - 3
        result.append({"taxa": n, "trees": len(trees), "clade_rank": base_rank,
                       "clade_and_depth_rank": augmented_rank, "missing_directions": n - 3})
    return {"exact_rational_information_ranks": result}


def check_weighted_laws_and_example():
    rng = random.Random(20261129)
    count = 0
    for n in range(4, 8):
        trees = all_trees((1 << n) - 1)
        for _ in range(10):
            sample = rng.sample(trees, min(12, len(trees)))
            weights = [Fraction(rng.randrange(0, 10), rng.randrange(1, 8)) for _ in sample]
            summary = implementation.summarize(sample, True, weights)
            numbering = [Fraction(rng.randrange(-20, 20), rng.randrange(1, 8)) for _ in range(n - 1)]
            matrix = implementation.distance_matrix(summary, numbering)
            literal = [independent_features(t)[2] for t in sample]
            for i, j in combinations(range(n), 2):
                pair = tuple(sorted((summary["taxa"][i], summary["taxa"][j])))
                expected = 2 * sum(w * numbering[profile[pair]] for w, profile in zip(weights, literal)) / sum(weights)
                assert matrix[i][j] == expected
            count += 1
    positive, negative = implementation.witness(4, 0)
    p, q = (implementation.summarize(trees, True) for trees in (positive, negative))
    matrices = [implementation.distance_matrix(summary, [4, 3, 1]) for summary in (p, q)]
    topologies = [implementation.upgma(summary["taxa"], matrix) for summary, matrix in zip((p, q), matrices)]
    assert topologies == ["(('0','1'),('2','3'));", "(('0','2'),('1','3'));"]
    no_hinges = dict(p)
    del no_hinges["hinge_moments"]
    assert implementation.distance_matrix(no_hinges) == implementation.distance_matrix(p)
    try:
        implementation.distance_matrix(no_hinges, [4, 3, 1])
    except ValueError as error:
        assert "not recoverable" in str(error)
    else:
        raise AssertionError("Non-affine clade-only input should be rejected")
    roundtrip = implementation.parse_newick("\n".join(implementation.newick(t) + ";" for t in positive))
    assert roundtrip == positive
    return {"weighted_laws": count, "same_clades_different_upgma": topologies,
            "nonaffine_clade_only_rejection": "passed", "newick_roundtrip": "passed"}


def main():
    report = {"arithmetic": "exact integers and fractions", "lean_compilation": "not performed"}
    for check in (check_tree_bridge_and_reconstruction, check_witnesses,
                  check_information_ranks, check_weighted_laws_and_example):
        report.update(check())
    report["status"] = "passed"
    output = ROOT / "checks" / "results.json"
    output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
