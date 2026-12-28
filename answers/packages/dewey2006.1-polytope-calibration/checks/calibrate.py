"""Exact rational likelihood and decoder certificates on finite alignment DAGs."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import prod


@dataclass(frozen=True)
class Edge:
    tail: int
    head: int
    coefficient: Q
    powers: tuple
    label: object = None

    def weight(self, theta):
        return self.coefficient * prod(theta[i] for i in self.powers)


@dataclass(frozen=True)
class Bounds:
    lower: tuple
    upper: tuple

    def __post_init__(self):
        lower, upper = tuple(map(Q, self.lower)), tuple(map(Q, self.upper))
        if len(lower) != len(upper) or any(not 0 < lo <= hi for lo, hi in zip(lower, upper)):
            raise ValueError("box endpoints must be positive, ordered and equal in dimension")
        object.__setattr__(self, "lower", lower)
        object.__setattr__(self, "upper", upper)

    def corners(self):
        return product(*(tuple(dict.fromkeys((lo, hi)))
                         for lo, hi in zip(self.lower, self.upper)))

    def halves(self):
        if not self.lower:
            return ()
        axis = max(range(len(self.lower)), key=lambda j: self.upper[j] - self.lower[j])
        lo, hi = self.lower[axis], self.upper[axis]
        if lo == hi:
            return ()
        mid = (lo + hi) / 2
        return (
            Bounds(self.lower, self.upper[:axis] + (mid,) + self.upper[axis + 1:]),
            Bounds(self.lower[:axis] + (mid,) + self.lower[axis + 1:], self.upper),
        )


class AlignmentDAG:
    """Vertices are topologically sorted. Labels may occur at most once per path."""

    def __init__(self, size, edges):
        if size < 1:
            raise ValueError("a source vertex is required")
        self.size = size
        self.edges = tuple(edges)
        grouped = [[] for _ in range(size)]
        for index, edge in enumerate(self.edges):
            if not 0 <= edge.tail < edge.head < size or edge.coefficient <= 0:
                raise ValueError("positive forward edges required")
            if any(not isinstance(i, int) or i < 0 for i in edge.powers):
                raise ValueError("parameter indices must be nonnegative integers")
            grouped[edge.tail].append(index)
        self.outgoing = tuple(tuple(group) for group in grouped)

    def messages(self, theta, labels=False):
        weights = [edge.weight(theta) for edge in self.edges]
        forward = [Q(0)] * self.size
        forward[0] = Q(1)
        for indices in self.outgoing:
            for index in indices:
                edge = self.edges[index]
                forward[edge.head] += forward[edge.tail] * weights[index]
        if not labels:
            return forward[-1]

        backward = [Q(0)] * self.size
        backward[-1] = Q(1)
        edge_mass = {}
        for indices in reversed(self.outgoing):
            for index in indices:
                edge = self.edges[index]
                suffix = weights[index] * backward[edge.head]
                backward[edge.tail] += suffix
                if edge.label is not None:
                    mass = forward[edge.tail] * suffix
                    edge_mass[edge.label] = edge_mass.get(edge.label, Q(0)) + mass
        return forward[-1], edge_mass

    def best(self, theta):
        suffix = [Q(0)] * self.size
        next_edge = [None] * self.size
        suffix[-1] = Q(1)
        for indices in reversed(self.outgoing):
            for index in indices:
                edge = self.edges[index]
                candidate = edge.weight(theta) * suffix[edge.head]
                if candidate > suffix[edge.tail]:
                    suffix[edge.tail] = candidate
                    next_edge[edge.tail] = index
        if suffix[0] == 0:
            return None
        result = []
        current = 0
        while current != self.size - 1:
            index = next_edge[current]
            result.append(index)
            current = self.edges[index].head
        return tuple(result)

    def common_best(self, bounds):
        corner_paths = iter(self.best(corner) for corner in bounds.corners())
        first = next(corner_paths)
        if all(path == first for path in corner_paths):
            return first
        return None

    def posterior_bounds(self, bounds, labels):
        total_lo, mass_lo = self.messages(bounds.lower, labels=True)
        total_hi, mass_hi = self.messages(bounds.upper, labels=True)
        if not total_lo:
            raise ValueError("target has no supported path")
        answer = {}
        for label in labels:
            event_lo, event_hi = mass_lo.get(label, Q(0)), mass_hi.get(label, Q(0))
            answer[label] = (
                event_lo / (event_lo + total_hi - event_hi),
                event_hi / (event_hi + total_lo - event_lo),
            )
        return answer


def likelihood(block_counts, theta):
    return prod((dag.messages(theta) ** count for dag, count in block_counts.items()),
                start=Q(1))


def predictive_mass_and_witness(evaluation, weighted_points):
    """Use normalized points and weights fixed before evaluation."""
    weighted_points = tuple(weighted_points)
    if not weighted_points or any(weight <= 0 for weight, _ in weighted_points):
        raise ValueError("predictive support weights must be positive")
    if sum(weight for weight, _ in weighted_points) != 1:
        raise ValueError("predictive weights must sum to one")
    blocks = Counter(evaluation)
    masses = [likelihood(blocks, point) for _, point in weighted_points]
    mass = sum(weight * value for (weight, _), value in zip(weighted_points, masses))
    witness_index = max(range(len(masses)), key=masses.__getitem__)
    return mass, weighted_points[witness_index][1]


def certify(target, evaluation, predictive_mass, delta, box, depth, labels, contract):
    """Retain a conservative cover and optionally a common decoder.

    Contract may shrink any box while preserving its feasible points.
    None certifies an empty intersection.
    """
    if not 0 < delta < 1 or depth < 0 or predictive_mass < 0:
        raise ValueError("invalid confidence setting")
    labels = tuple(labels)
    blocks = Counter(evaluation)
    retained = []
    counts = {"impossible": 0, "likelihood": 0, "retained": 0}

    def visit(bounds, remaining):
        bounds = contract(bounds)
        if bounds is None:
            counts["impossible"] += 1
        elif likelihood(blocks, bounds.upper) < delta * predictive_mass:
            counts["likelihood"] += 1
        else:
            halves = bounds.halves() if remaining else ()
            if halves:
                for child in halves:
                    visit(child, remaining - 1)
            else:
                retained.append(bounds)
                counts["retained"] += 1

    visit(box, depth)
    if not retained:
        return None, None, counts
    first = target.common_best(retained[0])
    decoder = first if all(target.common_best(part) == first for part in retained[1:]) else None
    intervals = [target.posterior_bounds(part, labels) for part in retained]
    return decoder, {
        label: (min(interval[label][0] for interval in intervals),
                max(interval[label][1] for interval in intervals))
        for label in labels
    }, counts
