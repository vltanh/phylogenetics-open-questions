"""Validate split coordinates and a quartet in a supplied cyclic taxon order."""

from dataclasses import dataclass
from itertools import combinations
from math import log, sqrt


_EMPTY = (float("-inf"), (-1, -1))


class RangeMaximum:
    """Point increase and half-open interval maximum."""

    def __init__(self, length):
        self.capacity = 1 << (length - 1).bit_length()
        self.tree = [_EMPTY] * (2 * self.capacity)

    def increase(self, index, value):
        node = self.capacity + index
        if value <= self.tree[node]:
            return
        self.tree[node] = value
        while node > 1:
            node //= 2
            self.tree[node] = max(self.tree[2 * node], self.tree[2 * node + 1])

    def maximum(self, start, stop):
        start += self.capacity
        stop += self.capacity
        largest = _EMPTY
        while start < stop:
            if start % 2:
                largest = max(largest, self.tree[start])
                start += 1
            if stop % 2:
                stop -= 1
                largest = max(largest, self.tree[stop])
            start //= 2
            stop //= 2
        return largest


def split_weights(distance):
    """Signed split coordinates, keyed by the two gap indices."""
    n = len(distance)
    result = {}
    for i, j in combinations(range(n), 2):
        after_i, after_j = (i + 1) % n, (j + 1) % n
        result[i, j] = (
            distance[i][j] + distance[after_i][after_j]
            - distance[i][after_j] - distance[after_i][j]
        ) / 2
    return result


def strongest_crossing(n, weights):
    """Return a crossing that maximizes the smaller weight, or None."""
    by_start = RangeMaximum(n)
    by_end = RangeMaximum(n)
    for i, j in sorted(weights, key=lambda chord: (-weights[chord], chord)):
        largest_end, chord = by_start.maximum(i + 1, j)
        if largest_end > j:
            return (i, j), chord
        largest_negative_start, chord = by_end.maximum(i + 1, j)
        if largest_negative_start > -i:
            return (i, j), chord
        by_start.increase(i, (j, (i, j)))
        by_end.increase(j, (-i, (i, j)))
    return None


def quartet_gap(distance, quartet):
    """Largest minus second-largest of the three opposing-pair sums."""
    a, b, c, e = quartet
    sums = sorted((
        distance[a][b] + distance[c][e],
        distance[a][c] + distance[b][e],
        distance[a][e] + distance[b][c],
    ))
    return sums[2] - sums[1]


@dataclass
class Validation:
    weights: dict
    half_width: object
    order_failures: tuple
    crossing: tuple
    quartet: tuple
    gap: object
    rejects_additivity: bool


def validate(distance, epsilon):
    """Use distances already indexed in the reported order and a common radius."""
    n = len(distance)
    if n < 4 or any(len(row) != n for row in distance):
        raise ValueError("expected a square distance array on at least four taxa")
    if not epsilon >= 0:
        raise ValueError("epsilon must be nonnegative")
    if any(distance[i][i] != 0 for i in range(n)):
        raise ValueError("the distance diagonal must be zero")
    if any(distance[i][j] != distance[j][i] for i, j in combinations(range(n), 2)):
        raise ValueError("the distance array must be symmetric")
    weights = split_weights(distance)
    failing = tuple(chord for chord, value in weights.items() if value < -2 * epsilon)
    crossing = strongest_crossing(n, weights)
    gaps = sorted(crossing[0] + crossing[1])
    quartet = tuple((gap + 1) % n for gap in gaps)
    gap = quartet_gap(distance, quartet)
    return Validation(weights, 2 * epsilon, failing, crossing, quartet, gap, gap > 4 * epsilon)


def bounded_radius(n, observations, bound, alpha):
    """Hoeffding radius for the means of observations taking values in [0, bound]."""
    if n < 4 or observations < 1 or bound < 0 or not 0 < alpha < 1:
        raise ValueError("invalid radius parameters")
    return bound * sqrt(log(n * (n - 1) / alpha) / (2 * observations))
