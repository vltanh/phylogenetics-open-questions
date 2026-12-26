"""Fit the full four-taxon MSC clade model using exact rational arithmetic."""

import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
from heapq import heappop, heappush
from itertools import combinations, count
import json
from pathlib import Path


POSITIONS = tuple(combinations(range(4), 2)) + tuple(combinations(range(4), 3))
# Each row has coefficients for the monomials 1, x, y, xy, xy^3.
CATERPILLAR = (
    (1, -Q(2, 3), 0, 0, -Q(1, 9)),
    (0, Q(1, 3), 0, 0, -Q(1, 9)),
    (0, 0, 0, Q(1, 6), Q(1, 18)),
    (0, Q(1, 3), 0, 0, -Q(1, 9)),
    (0, 0, 0, Q(1, 6), Q(1, 18)),
    (0, 0, Q(1, 3), -Q(1, 6), Q(1, 18)),
    (1, 0, -Q(2, 3), -Q(1, 3), Q(1, 6)),
    (0, 0, Q(1, 3), -Q(1, 6), 0),
    (0, 0, 0, Q(1, 6), 0),
    (0, 0, 0, Q(1, 6), 0),
)
BALANCED = (
    (1, -Q(2, 3), 0, -Q(1, 9), 0),
    *((0, 0, 0, Q(2, 9), 0),) * 4,
    (1, 0, -Q(2, 3), -Q(1, 9), 0),
    (0, 0, Q(1, 3), -Q(1, 6), 0),
    (0, 0, Q(1, 3), -Q(1, 6), 0),
    (0, Q(1, 3), 0, -Q(1, 6), 0),
    (0, Q(1, 3), 0, -Q(1, 6), 0),
)


@dataclass(frozen=True)
class Topology:
    shape: str
    labels: tuple[str, str, str, str]

    @property
    def table(self):
        return CATERPILLAR if self.shape == "caterpillar" else BALANCED

    @property
    def tree(self):
        a, b, c, d = self.labels
        if self.shape == "caterpillar":
            return (((a, b), c), d)
        return ((a, b), (c, d))

    @property
    def coordinates(self):
        return tuple(frozenset(self.labels[i] for i in pos) for pos in POSITIONS)

    def inverse(self, values):
        ab, ac, _, _, _, cd, _, abd, acd, _ = values
        if self.shape == "caterpillar":
            return (1 - ab + ac, 3 * (abd + acd)), (Q(2), Q(6))
        return (Q(3, 2) * (1 - ab - ac / 2), Q(3, 2) * (1 - cd - ac / 2)), (
            Q(9, 4),
            Q(9, 4),
        )


def candidates(labels):
    labels = tuple(sorted(labels))
    for d in labels:
        side = tuple(a for a in labels if a != d)
        for a, b in combinations(side, 2):
            c = next(c for c in side if c not in (a, b))
            yield Topology("caterpillar", (a, b, c, d))
    a, *rest = labels
    for b in rest:
        c, d = [c for c in rest if c != b]
        yield Topology("balanced", (a, b, c, d))


def monomials(x, y):
    return (Q(1), x, y, x * y, x * y**3)


def law(table, x, y):
    features = monomials(x, y)
    return tuple(sum(c * f for c, f in zip(row, features)) for row in table)


def clip(value):
    return min(Q(1), max(Q(0), value))


def residual(values, law_values):
    return max(abs(p - q) for p, q in zip(values, law_values))


def lower_bound(table, values, box):
    (xl, xu), (yl, yu) = box
    lower_features = monomials(xl, yl)
    upper_features = monomials(xu, yu)
    bound = Q(0)
    for p, row in zip(values, table):
        lower, upper = Q(0), Q(0)
        for coefficient, lo, hi in zip(row, lower_features, upper_features):
            first, last = coefficient * lo, coefficient * hi
            lower += min(first, last)
            upper += max(first, last)
        bound = max(bound, lower - p, p - upper)
    return bound


def bisect(box):
    axis = max(range(2), key=lambda i: box[i][1] - box[i][0])
    lo, hi = box[axis]
    mid = (lo + hi) / 2
    for replacement in ((lo, mid), (mid, hi)):
        child = list(box)
        child[axis] = replacement
        yield tuple(child)


def fit(taxa, frequencies, tolerance=Q(1, 4000)):
    """Return a feasible fit and a validated additive residual tolerance."""
    if tolerance <= 0:
        raise ValueError("tolerance must be positive")
    if len(taxa) != 4 or len(set(taxa)) != 4:
        raise ValueError("exactly four distinct taxa are required")
    models = []
    for topology in candidates(taxa):
        values = tuple(Q(frequencies.get(clade, 0)) for clade in topology.coordinates)
        center, norm = topology.inverse(values)
        x, y = map(clip, center)
        models.append((residual(values, law(topology.table, x, y)),
                       topology, values, center, norm, (x, y)))
    best, best_tree, _, _, _, best_point = min(models, key=lambda model: model[0])
    initial_best = best
    queue, queue_id = [], count()
    evaluated = len(models)

    def consider(topology, values, box):
        nonlocal best, best_tree, best_point, evaluated
        bound = lower_bound(topology.table, values, box)
        if bound >= best - tolerance:
            return
        x, y = ((lo + hi) / 2 for lo, hi in box)
        score = residual(values, law(topology.table, x, y))
        evaluated += 1
        if score < best:
            best, best_tree, best_point = score, topology, (x, y)
        if bound < best - tolerance:
            heappush(queue, (bound, next(queue_id), topology, values, box))

    for _, topology, values, center, norm, _ in models:
        box = tuple(
            (max(Q(0), point - width * initial_best),
             min(Q(1), point + width * initial_best))
            for point, width in zip(center, norm)
        )
        if all(lo <= hi for lo, hi in box):
            consider(topology, values, box)
    while queue and queue[0][0] < best - tolerance:
        _, _, topology, values, box = heappop(queue)
        for child in bisect(box):
            consider(topology, values, child)
    return {
        "tree": best_tree.tree,
        "shape": best_tree.shape,
        "branch_survivals": [str(value) for value in best_point],
        "residual": str(best),
        "minimum_lower_bound": str(max(Q(0), best - tolerance)),
        "tolerance": str(tolerance),
        "feasible_evaluations": evaluated,
    }


def parse_sample(payload):
    taxa = payload["taxa"]
    if len(taxa) != 4 or len(set(taxa)) != 4 or any(not isinstance(a, str) for a in taxa):
        raise ValueError("taxa must be four distinct strings")
    if ("trees" in payload) == ("frequencies" in payload):
        raise ValueError("supply either trees or frequencies")
    if "trees" in payload:
        trees = payload["trees"]
        if not trees:
            raise ValueError("supply at least one rooted binary gene tree")
        result = {}

        def visit(tree):
            if isinstance(tree, str):
                return frozenset((tree,))
            if not isinstance(tree, list) or len(tree) != 2:
                raise ValueError("trees must be nested binary pairs of taxon labels")
            left, right = map(visit, tree)
            if left & right:
                raise ValueError("each taxon must occur once per tree")
            clade = left | right
            if 2 <= len(clade) <= 3:
                result[clade] = result.get(clade, 0) + 1
            return clade

        for tree in trees:
            if visit(tree) != frozenset(taxa):
                raise ValueError("all trees must have the listed taxa")
        return taxa, {clade: Q(number, len(trees)) for clade, number in result.items()}
    result = {}
    for record in payload["frequencies"]:
        clade = frozenset(record["clade"])
        frequency = Q(str(record["frequency"]))
        if not 2 <= len(clade) <= 3 or not clade <= set(taxa):
            raise ValueError("frequency records must name a two- or three-taxon clade")
        if clade in result or not 0 <= frequency <= 1:
            raise ValueError("clades must be distinct with probabilities in [0,1]")
        result[clade] = frequency
    return taxa, result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--tolerance", type=Q, default=Q(1, 4000))
    args = parser.parse_args()
    try:
        taxa, frequencies = parse_sample(json.loads(args.input.read_text()))
        print(json.dumps(fit(taxa, frequencies, args.tolerance), indent=2))
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
