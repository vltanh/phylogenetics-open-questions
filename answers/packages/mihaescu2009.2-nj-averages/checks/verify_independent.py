"""Audit score witnesses and all NJ ties on exact labelled tree inputs."""

from fractions import Fraction
from itertools import combinations
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from row_budget import canonical_split, nj_results


def labelled_trees(size):
    """Give internal vertices negative labels and insert the last leaf on each edge."""
    if size == 3:
        yield ((-1, 0), (-1, 1), (-1, 2))
        return
    vertex = 2 - size
    for edges in labelled_trees(size - 1):
        for index, (a, b) in enumerate(edges):
            yield edges[:index] + edges[index + 1:] + (
                (a, vertex), (b, vertex), (vertex, size - 1)
            )


def split_metric(edges, size):
    whole = set(range(size))
    parts, cherries, internal = [], set(), set()
    for index, (start, end) in enumerate(edges):
        side = {start}
        while True:
            expanded = side | {
                b if a in side else a
                for k, (a, b) in enumerate(edges)
                if k != index and (a in side or b in side)
            }
            if side == expanded:
                break
            side = expanded
        side &= whole
        opposite = whole - side
        length = 11 if max(start, end) >= 0 else 1 + index % 3
        parts.append((side, opposite, length))
        if min(len(side), len(opposite)) > 1:
            internal.add(min(frozenset(side), frozenset(opposite), key=split_mask))
        for leaves in (side, opposite):
            if len(leaves) == 2:
                cherries.add(tuple(sorted(leaves)))
    metric = [[sum(
        length for side, opposite, length in parts
        if (i in side) != (j in side)
    ) for j in range(size)] for i in range(size)]
    mu = min(length for side, opposite, length in parts if min(len(side), len(opposite)) > 1)
    return parts, cherries, internal, metric, mu


def split_mask(leaves):
    return sum(1 << x for x in leaves)


def witness_checks(parts, cherries, metric, mu):
    size = len(metric)
    rows = list(map(sum, metric))
    score = lambda i, j: (size - 2) * metric[i][j] - rows[i] - rows[j]
    for i, j in combinations(range(size), 2):
        edge_score = sum(
            -2 * length * (
                1 if (i in side) != (j in side)
                else len(opposite) if i in side else len(side)
            ) for side, opposite, length in parts
        )
        assert score(i, j) == edge_score
        if (i, j) in cherries:
            continue
        shared = [(a, b) for a, b in cherries if {a, b} & {i, j}]
        if shared:
            assert all(score(i, j) - score(a, b) >= 2 * (size - 3) * mu for a, b in shared)
        else:
            assert size >= 6
            assert any(score(i, j) - score(a, b) >= (3 * size - 10) * mu for a, b in cherries)


def standard_nj(distance):
    """Independent exact NJ with explicit singleton leaf sets and the usual reduction."""
    size = len(distance)
    initial = {(frozenset((i,)), frozenset((j,))): Fraction(distance[i][j])
               for i in range(size) for j in range(size)}

    def visit(active, distances, splits):
        if len(active) == 3:
            yield splits
            return
        scores = {}
        for a, b in combinations(active, 2):
            scores[a, b] = ((len(active) - 2) * distances[a, b]
                            - sum(distances[a, x] + distances[b, x] for x in active))
        best = min(scores.values())
        for (a, b), score in scores.items():
            if score != best:
                continue
            survivors = active - {a, b}
            joined = a | b
            split = min(joined, frozenset(range(size)) - joined, key=split_mask)
            reduced = {(x, y): distances[x, y] for x in survivors for y in survivors}
            reduced[joined, joined] = Fraction()
            for x in survivors:
                value = (distances[a, x] + distances[b, x] - distances[a, b]) / 2
                reduced[x, joined] = reduced[joined, x] = value
            yield from visit(survivors | {joined}, reduced, splits | {split})

    yield from visit({frozenset((x,)) for x in range(size)}, initial, frozenset())


def error_inputs(metric, cherries, mu, rng):
    size = len(metric)
    pairs = list(combinations(range(size), 2))
    pair = rng.choice([pair for pair in pairs if pair not in cherries])
    yield perturb(metric, [(pair, Fraction(mu * 399, 100))])
    for signed, cap in [(False, Fraction(mu * 199, 100)), (True, Fraction(mu * 99, 100))]:
        capacity = [cap] * size
        rng.shuffle(pairs)
        entries = []
        for i, j in pairs:
            if signed or (i, j) not in cherries:
                height = min(capacity[i], capacity[j]) * Fraction(rng.randrange(1, 6), 5)
                entries.append(((i, j), height * rng.choice((-1, 1)) if signed else height))
                capacity[i] -= height
                capacity[j] -= height
        yield perturb(metric, entries)


def perturb(metric, entries):
    result = [row[:] for row in metric]
    for (i, j), height in entries:
        result[i][j] += height
        result[j][i] += height
    return result


def main():
    rng = Random(1744)
    for size in range(4, 8):
        for edges in labelled_trees(size):
            parts, cherries, internal, metric, mu = split_metric(edges, size)
            witness_checks(parts, cherries, metric, mu)
            expected = {frozenset(canonical_split(split_mask(split), size) for split in internal)}
            for data in error_inputs(metric, cherries, mu, rng):
                independent = {topology for topology in standard_nj(data)}
                assert independent == {frozenset(internal)}
                for recenter in (False, True):
                    actual = {run.splits for run in nj_results(data, all_ties=True, recenter=recenter)}
                    assert actual == expected
    print("PASS: labelled-tree witness census and independent exact NJ tie enumeration")


if __name__ == "__main__":
    main()
