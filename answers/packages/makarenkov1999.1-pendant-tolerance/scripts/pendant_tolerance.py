"""Exact weighted placement, tolerance paths and one-seed MW tree growth."""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import groupby


@dataclass(frozen=True)
class Moments:
    weight: F = F(0)
    linear: F = F(0)
    squared: F = F(0)

    def __add__(self, other):
        return Moments(self.weight + other.weight, self.linear + other.linear,
                       self.squared + other.squared)

    def __sub__(self, other):
        return Moments(self.weight - other.weight, self.linear - other.linear,
                       self.squared - other.squared)

    def farther(self, length):
        return Moments(self.weight, self.linear - length * self.weight,
                       self.squared - 2 * length * self.linear + length ** 2 * self.weight)


@dataclass(frozen=True)
class Quad:
    weight: F
    signed_weight: F
    linear: F
    signed_linear: F
    squared: F

    def value(self, location, height):
        t, h = location, height
        return (self.squared + self.weight * (t * t + h * h)
                + 2 * self.signed_weight * t * h
                - 2 * (self.signed_linear * t + self.linear * h))


def from_sides(other_side, child_side):
    total = other_side + child_side
    return Quad(total.weight, other_side.weight - child_side.weight,
                total.linear, other_side.linear - child_side.linear, total.squared)


@dataclass(frozen=True, order=True)
class Fit:
    residual: F
    height: F
    edge: int
    location: F


def edge_fit(quad, length, edge=0):
    """Lexicographically minimize exact residual and pendant length."""
    w, s = quad.weight, quad.signed_weight
    r, p = quad.linear, quad.signed_linear
    if not w:
        return Fit(F(0), F(0), edge, F(0))
    candidates = [
        (F(0), max(F(0), r / w)),
        (length, max(F(0), (r - s * length) / w)),
        (min(length, max(F(0), p / w)), F(0)),
    ]
    determinant = w * w - s * s
    if determinant > 0:
        location = (w * p - s * r) / determinant
        height = (w * r - s * p) / determinant
        if 0 <= location <= length and height >= 0:
            candidates.append((location, height))
    return min(
        Fit(quad.value(location, height), height, edge, location)
        for location, height in candidates
    )


class Backbone:
    """A connected finite tree with nonnegative edge lengths and integer vertices."""

    def __init__(self, edges):
        self.edges = tuple((u, v, F(length)) for u, v, length in edges)
        if not self.edges or any(length < 0 for _, _, length in self.edges):
            raise ValueError("expected a nonempty tree with nonnegative edge lengths")
        adjacency = {}
        for edge, (u, v, length) in enumerate(self.edges):
            adjacency.setdefault(u, []).append((v, edge, length))
            adjacency.setdefault(v, []).append((u, edge, length))
        root = self.edges[0][0]
        parent = {root: None}
        order = [root]
        for node in order:
            for child, edge, length in adjacency[node]:
                if parent[node] is not None and edge == parent[node][1]:
                    continue
                if child in parent:
                    raise ValueError("edges must form a tree")
                parent[child] = (node, edge, length)
                order.append(child)
        if len(order) != len(adjacency):
            raise ValueError("edges must form a connected tree")
        self.leaves = {node for node, neighbors in adjacency.items() if len(neighbors) == 1}
        self.order = order
        self.parent = parent

    def quadratics(self, observed):
        """Yield edge ID, length and score polynomial. Each value is (distance, weight)."""
        if not set(observed) <= self.leaves:
            raise ValueError("query distances must refer to leaves of the old tree")
        below = {node: Moments() for node in self.order}
        for leaf, (d, w) in observed.items():
            distance, weight = F(d), F(w)
            if weight < 0:
                raise ValueError("weights must be nonnegative")
            below[leaf] = Moments(weight, weight * distance, weight * distance ** 2)
        for child in reversed(self.order[1:]):
            parent, _, length = self.parent[child]
            below[parent] = below[parent] + below[child].farther(length)
        total = {self.order[0]: below[self.order[0]]}
        for child in self.order[1:]:
            parent, edge, length = self.parent[child]
            child_side = below[child].farther(length)
            rest = total[parent] - child_side
            total[child] = below[child] + rest.farther(length)
            quad = from_sides(rest, child_side)
            if self.edges[edge][0] != parent:
                # Re-expand from the other endpoint, swapping the roles of the sides.
                quad = from_sides(below[child], rest.farther(length))
            yield edge, length, quad

    def fit(self, observed):
        return min(edge_fit(quad, length, edge)
                   for edge, length, quad in self.quadratics(observed))

    def graft(self, fit, taxon, internal):
        u, v, length = self.edges[fit.edge]
        return Backbone(
            self.edges[:fit.edge] + self.edges[fit.edge + 1:] +
            ((u, internal, fit.location), (internal, v, length - fit.location),
             (internal, taxon, fit.height))
        )


def tolerance_path(fits):
    """Return residual-gap breakpoints and the winner at each inclusive threshold."""
    if not fits:
        raise ValueError("at least one candidate taxon is required")
    ordered = sorted(fits, key=lambda taxon: fits[taxon].residual)
    best_residual = fits[ordered[0]].residual
    winner = None
    path = []
    for residual, group in groupby(ordered, key=lambda taxon: fits[taxon].residual):
        previous = winner
        for taxon in group:
            if winner is None or (fits[taxon].height, taxon) < (fits[winner].height, winner):
                winner = taxon
        if winner != previous:
            path.append((residual - best_residual, winner))
    return tuple(path)


def grow(count, pairs, seed, tolerance):
    """Run the original two-tier selection from a specified positive seed pair.

    Taxa are integers 0 through count-1. Each key in pairs is the sorted pair of
    taxa, with value (distance, weight). An omitted entry gives zero weight.
    """
    tolerance = F(tolerance)
    if tolerance < 0 or count < 2 or len(set(seed)) != 2:
        raise ValueError("expected two seed taxa and a nonnegative tolerance")
    old = set(seed)
    if not old <= set(range(count)):
        raise ValueError("seed taxa must occur in the input")
    first, second = sorted(seed)
    start_distance, _ = pairs[first, second]
    if F(start_distance) <= 0:
        raise ValueError("the seed must have positive input distance")
    tree = Backbone(((first, second, start_distance),))
    history = []
    for internal in range(count, 2 * count - 2):
        fits = {
            taxon: tree.fit({
                leaf: pairs.get(tuple(sorted((leaf, taxon))), (0, 0))
                for leaf in old
            })
            for taxon in range(count) if taxon not in old
        }
        path = tolerance_path(fits)
        chosen = next(taxon for threshold, taxon in reversed(path) if threshold <= tolerance)
        certificate = fits[chosen]
        tree = tree.graft(certificate, chosen, internal)
        old.add(chosen)
        history.append((chosen, certificate, path))
    return tree, tuple(history)


if __name__ == "__main__":
    data = {(0, 1): (2, 1), (0, 2): (2, 1), (1, 2): (2, 1),
            (0, 3): (1, 1), (1, 3): (F(1, 2), 1), (2, 3): (2, 1)}
    tree, steps = grow(4, data, (0, 1), F(1, 8))
    for taxon, fit, path in steps:
        print(f"taxon {taxon}, residual {fit.residual}, pendant {fit.height}, path {path}")
    for edge in tree.edges:
        print(edge)
