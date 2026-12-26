"""Exact conditional PD and estimated coverage for marks on a subdivided tree."""

from collections import Counter
from fractions import Fraction
from functools import cache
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
    return axis + [_endpoint(n, singletons, doubletons)]


def _endpoint(n, singletons, doubletons):
    numerator = (n - 1) * singletons
    denominator = numerator + 2 * doubletons
    reference_factor = Fraction(numerator, denominator) if denominator else Fraction(1)
    return 1 - Fraction(singletons, n) * reference_factor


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


class Moments(NamedTuple):
    probability: Fraction
    mean: Fraction | None
    second: Fraction | None

    @property
    def variance(self):
        return None if self.mean is None else self.second - self.mean**2


class Crossing(NamedTuple):
    success: Moments
    by_depth: tuple[Moments, ...]

    @property
    def failure_probability(self):
        return 1 - self.success.probability


def _survivors(n, profile, target):
    """Probability of a first crossing by depth without drawing a forbidden mark."""
    active = {profile: Fraction(1)}
    arrived = [Fraction(0)] * (n + 1)
    for depth in range(n + 1):
        future = Counter()
        for state, weight in active.items():
            counts = dict(state)
            if depth:
                singles = sum(v for (_, k), v in state if k == 1)
                doubles = sum(v for (_, k), v in state if k == 2)
                if _endpoint(depth, singles, doubles) >= target:
                    arrived[depth] += weight
                    continue
            if depth == n:
                continue
            for (a, k), size in state:
                if a == k:
                    continue
                next_counts = counts.copy()
                if size == 1:
                    del next_counts[a, k]
                else:
                    next_counts[a, k] -= 1
                next_counts[a, k + 1] = counts.get((a, k + 1), 0) + 1
                next_state = tuple(sorted(next_counts.items()))
                future[next_state] += weight * Fraction(size * (a - k), n - depth)
        active = future
        if not active:
            break
    return tuple(arrived)


def first_crossing(edges, marks, root, target, *, rooted=True):
    """Stop at the first nonempty prefix whose estimated coverage reaches target.

    Depth probabilities are unconditional. Moments are conditional on success in
    that bin. Index zero is empty. Undefined moments have value None.
    """
    marks = list(marks)
    n = len(marks)
    target = Fraction(target)
    if not n or not 0 <= target <= 1:
        raise ValueError("expected nonempty marks and a target in [0, 1]")
    segments = tree_requirements(edges, [v for v, _ in marks], root, rooted)

    @cache
    def survivors(profile):
        return _survivors(n, profile, target)

    def signed(required, banned=frozenset()):
        if not required:
            caps = Counter(c for i, (_, c) in enumerate(marks) if i not in banned)
            histogram = Counter((a, 0) for a in caps.values())
            return survivors(tuple(sorted(histogram.items())))
        head, *tail = required
        a = signed(tail, banned)
        b = signed(tail, banned | head)
        return tuple(x - y for x, y in zip(a, b))

    def accumulate(raw, coefficient, groups):
        for m, mass in enumerate(signed(groups)):
            raw[m] += coefficient * mass

    probability = signed(())
    first = [Fraction(0)] * (n + 1)
    second = [Fraction(0)] * (n + 1)
    for length, need in segments:
        accumulate(first, length, need)
        for other_length, other_need in segments:
            accumulate(second, length * other_length, need + other_need)

    def moments(z, x, y):
        return Moments(z, x / z, y / z) if z else Moments(z, None, None)

    return Crossing(
        moments(sum(probability), sum(first), sum(second)),
        tuple(moments(*row) for row in zip(probability, first, second)),
    )
