"""Exact conditional PD and estimated coverage for marks on a subdivided tree."""

from collections import Counter
from fractions import Fraction
from math import comb

from typing import NamedTuple


class Point(NamedTuple):
    depth: int
    coverage: Fraction
    mean: Fraction
    second: Fraction

    @property
    def variance(self):
        return self.second - self.mean**2


class Interpolated(NamedTuple):
    lower: Point
    upper: Point
    weight: Fraction
    coverage: Fraction
    mean: Fraction
    second: Fraction

    @property
    def variance(self):
        return self.second - self.mean**2


def coverage_axis(categories):
    counts = Counter(categories)
    n = sum(counts.values())
    if not n:
        raise ValueError("a reference sample must contain a mark")
    axis = [
        1 - sum(
            Fraction(count * comb(n - count, m), n * comb(n - 1, m))
            for count in counts.values()
        )
        for m in range(n)
    ]
    singletons = sum(count == 1 for count in counts.values())
    doubletons = sum(count == 2 for count in counts.values())
    numerator = (n - 1) * singletons
    denominator = numerator + 2 * doubletons
    reference_factor = Fraction(numerator, denominator) if denominator else Fraction(1)
    return axis + [1 - Fraction(singletons, n) * reference_factor]


def tree_requirements(edges, mark_vertices, root, rooted):
    """Take an undirected tree whose vertices include each marked position and the root."""
    adjacency = {root: []}
    for u, v, length in edges:
        length = Fraction(length)
        if u == v or length < 0:
            raise ValueError("edges need distinct endpoints and nonnegative lengths")
        adjacency.setdefault(u, []).append((v, length))
        adjacency.setdefault(v, []).append((u, length))

    parent = {root: root}
    order = [(root, Fraction(0))]
    for vertex, _ in order:
        for neighbor, length in adjacency[vertex]:
            if vertex != root and neighbor == parent[vertex]:
                continue
            if neighbor in parent:
                raise ValueError("edges must form a tree")
            parent[neighbor] = vertex
            order.append((neighbor, length))
    if len(parent) != len(adjacency):
        raise ValueError("edges must be connected to the root")

    below = {vertex: set() for vertex in parent}
    for index, vertex in enumerate(mark_vertices):
        if vertex not in below:
            raise ValueError("each mark must lie on a tree vertex")
        below[vertex].add(index)
    marks = frozenset(range(len(mark_vertices)))
    segments = []
    for vertex, length in reversed(order[1:]):
        distal = frozenset(below[vertex])
        required = (distal,) if rooted else (distal, marks - distal)
        segments.append((length, required))
        below[parent[vertex]].update(distal)
    return segments


def all_hit_probability(n, m, required):
    def signed_count(index, banned):
        if index == len(required):
            return comb(n - len(banned), m)
        miss = banned | required[index]
        return signed_count(index + 1, banned) - signed_count(index + 1, miss)

    return Fraction(signed_count(0, frozenset()), comb(n, m))


def coverage_curve(edges, marks, root, *, rooted=True):
    """Return size-labelled moments for (vertex, category) marks, including repetitions."""
    marks = list(marks)
    vertices = [vertex for vertex, _ in marks]
    axis = coverage_axis(category for _, category in marks)
    segments = tree_requirements(edges, vertices, root, rooted)
    n = len(marks)
    points = []
    for depth, coverage in enumerate(axis):
        def hit(required):
            return all_hit_probability(n, depth, required)

        mean = sum((length * hit(sets) for length, sets in segments), Fraction(0))
        second = sum((
            length * other_length * hit(sets + other_sets)
            for length, sets in segments
            for other_length, other_sets in segments
        ), Fraction(0))
        points.append(Point(depth, coverage, mean, second))
    return tuple(points)


def at_coverage(points, target):
    """Return all matched sizes or the adjacent-size mixture for a strict interior gap."""
    target = Fraction(target)
    matches = tuple(point for point in points if point.coverage == target)
    if matches:
        return matches
    for low, high in zip(points, points[1:]):
        if low.coverage < target < high.coverage:
            t = (target - low.coverage) / (high.coverage - low.coverage)
            return (Interpolated(
                low, high, t, target,
                (1 - t) * low.mean + t * high.mean,
                (1 - t) * low.second + t * high.second,
            ),)
    raise ValueError("target lies outside the estimated coverage range")
