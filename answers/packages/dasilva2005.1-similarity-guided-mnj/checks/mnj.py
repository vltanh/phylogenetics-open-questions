"""Exact rational multiple neighbor joining on a single dissimilarity matrix."""

import argparse
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path


@dataclass(frozen=True)
class Forest:
    # Each nested tuple is an unordered rooted binary cluster in canonical order.
    roots: tuple
    masks: tuple
    distances: tuple
    settled: Fraction
    splits: frozenset

    @property
    def length(self):
        return self.settled + sum(map(sum, self.distances)) / (
            2 * (len(self.roots) - 1)
        )

    @property
    def completion_lower_bound(self):
        return self.settled + sum(
            min(value for j, value in enumerate(row) if j != i)
            for i, row in enumerate(self.distances)
        ) / 2


@dataclass(frozen=True)
class Proposal:
    parent: Forest
    i: int
    j: int
    splits: frozenset


def initial(matrix):
    n = len(matrix)
    if n < 3 or any(len(row) != n for row in matrix):
        raise ValueError("expected a square matrix on at least three taxa")
    distances = tuple(tuple(Fraction(value) for value in row) for row in matrix)
    for i in range(n):
        if distances[i][i] or any(
            distances[i][j] != distances[j][i] for j in range(i)
        ):
            raise ValueError("expected a symmetric matrix with diagonal zero")
    return Forest(tuple((i,) for i in range(n)), tuple(1 << i for i in range(n)),
                  distances, Fraction(0), frozenset())


def join(forest, i, j, full):
    d = forest.distances
    cluster = (forest.roots[i], forest.roots[j])
    mask = forest.masks[i] | forest.masks[j]
    order = [k for k in range(len(d)) if k != i and k != j]
    order.append(-1)
    order.sort(key=lambda k: mask if k == -1 else forest.masks[k])
    reduced = {k: (d[i][k] + d[j][k] - d[i][j]) / 2 for k in order if k != -1}
    rows = tuple(
        tuple(Fraction(0) if k == l else reduced[l] if k == -1
              else reduced[k] if l == -1 else d[k][l] for l in order)
        for k in order
    )
    roots = tuple(cluster if k == -1 else forest.roots[k] for k in order)
    masks = tuple(mask if k == -1 else forest.masks[k] for k in order)
    return Forest(roots, masks, rows, forest.settled + d[i][j],
                  forest.splits | {min(mask, full ^ mask)})


def eligible(forest, absolute, relative):
    d = forest.distances
    m = len(d)
    rows = list(map(sum, d))
    total = sum(rows) / 2
    scores = [
        (forest.settled + (total + ((m - 2) * d[i][j] - rows[i] - rows[j]) / 2)
         / (m - 2), i, j)
        for i, j in combinations(range(m), 2)
    ]
    best = min(score for score, _, _ in scores)
    cutoff = best + absolute + relative * abs(best)
    return ((score, i, j) for score, i, j in scores if score <= cutoff)


def compatible(a, b, full):
    return not (a & b and a & (full ^ b) and (full ^ a) & b
                and (full ^ a) & (full ^ b))


def reference_lower_bound(splits, reference, full):
    return 2 * sum(any(not compatible(a, b, full) for a in splits)
                   for b in reference)


def farthest_first(ranked, limit):
    """Ranked pairs of (length, object with .splits); stable prior order breaks ties."""
    if len(ranked) <= limit:
        return list(ranked)
    selected = [ranked[0]]
    nearest = [len(ranked[0][1].splits ^ candidate.splits)
               for _, candidate in ranked]
    nearest[0] = -1
    for _ in range(1, limit):
        index = max(range(len(ranked)), key=nearest.__getitem__)
        selected.append(ranked[index])
        nearest[index] = -1
        splits = ranked[index][1].splits
        for j, (_, candidate) in enumerate(ranked):
            if nearest[j] >= 0:
                nearest[j] = min(nearest[j], len(splits ^ candidate.splits))
    return selected


def enumerate_mnj(matrix, *, absolute=0, relative=0, beam=None, beam_slack=None,
                  max_length=None, reference=None, radius=None):
    """Unique admissible unrooted split signatures, with length and one Newick."""
    start = initial(matrix)
    n = len(start.roots)
    full = (1 << n) - 1
    absolute, relative = Fraction(absolute), Fraction(relative)
    beam_slack = None if beam_slack is None else Fraction(beam_slack)
    max_length = None if max_length is None else Fraction(max_length)
    if (absolute < 0 or relative < 0
            or (beam is not None and (type(beam) is not int or beam < 1))
            or (beam_slack is not None and (beam_slack < 0 or beam is None))):
        raise ValueError("invalid slack or beam options")
    if (reference is None) != (radius is None):
        raise ValueError("a reference and a nonnegative radius must be supplied together")
    if reference is not None:
        reference = frozenset(reference)
        if (type(radius) is not int or radius < 0 or len(reference) != n - 3
                or any(type(split) is not int or not (0 < split < full) or split != min(split, full ^ split)
                       or min(split.bit_count(), (full ^ split).bit_count()) < 2
                       for split in reference)
                or any(not compatible(a, b, full) for a, b in combinations(reference, 2))):
            raise ValueError("expected a complete binary reference in canonical split masks")

    frontier = [start]
    counts = [1]
    for m in range(n, 3, -1):
        unique = {}
        for parent in frontier:
            if max_length is not None and parent.completion_lower_bound > max_length:
                continue
            for score, i, j in eligible(parent, absolute, relative):
                mask = parent.masks[i] | parent.masks[j]
                splits = parent.splits | {min(mask, full ^ mask)}
                if splits in unique:
                    continue
                if (reference is not None
                        and reference_lower_bound(splits, reference, full) > radius):
                    continue
                if m == 4 and max_length is not None and score > max_length:
                    continue
                unique[splits] = (score, Proposal(parent, i, j, splits))
        ranked = sorted(unique.values(), key=lambda item: (item[0], sorted(item[1].splits)))
        if beam is not None and ranked:
            if beam_slack is not None:
                best = ranked[0][0]
                ranked = [item for item in ranked if item[0] <= best + beam_slack]
            ranked = farthest_first(ranked, beam)
        frontier = [join(p.parent, p.i, p.j, full) for _, p in ranked]
        counts.append(len(frontier))
    if n == 3 and max_length is not None and start.length > max_length:
        frontier = []
        counts[0] = 0
    return {f.splits: (f.length, newick(f.roots)) for f in frontier}, counts


def newick(roots):
    def visit(cluster):
        if len(cluster) == 1:
            return f"t{cluster[0]}"
        return "(" + ",".join(map(visit, cluster)) + ")"
    return "(" + ",".join(map(visit, roots)) + ");"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("matrix", type=Path, help="JSON square array of rational values")
    parser.add_argument("--absolute", default="0", help="local additive slack")
    parser.add_argument("--relative", default="0", help="local relative slack")
    parser.add_argument("--beam", type=int)
    parser.add_argument("--beam-slack", help="beam-wide additive length band")
    parser.add_argument("--max-length", help="absolute final BME cap")
    parser.add_argument("--reference", nargs="*", type=int, help="canonical split masks")
    parser.add_argument("--radius", type=int, help="maximum unweighted RF distance")
    args = parser.parse_args()
    matrix = json.loads(args.matrix.read_text(), parse_float=Fraction)
    answers, counts = enumerate_mnj(
        matrix, absolute=args.absolute, relative=args.relative, beam=args.beam,
        beam_slack=args.beam_slack, max_length=args.max_length,
        reference=args.reference, radius=args.radius,
    )
    print(json.dumps({
        "retained_by_depth": counts,
        "trees": [{"splits": sorted(splits), "length": str(length), "newick": tree}
                  for splits, (length, tree) in answers.items()],
    }, indent=2))


if __name__ == "__main__":
    main()
