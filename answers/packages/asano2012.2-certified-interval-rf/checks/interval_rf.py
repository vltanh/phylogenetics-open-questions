"""Certified Robinson--Foulds comparison of interval-encoded cluster MULTISETS.

The randomized stage only proposes matches. Every accepted match is checked by
exact rectangle counts. The return value is twice the RF distance, an integer;
no half-integer information is lost. The algorithm accepts different leaf orders.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from random import Random
from typing import Hashable, Iterable, Sequence

Interval = tuple[int, int]
Intervals = tuple[Interval, ...]


def normalize(intervals: Iterable[Interval]) -> Intervals:
    out: list[Interval] = []
    for left, right in sorted(intervals):
        if left > right:
            continue
        if out and left <= out[-1][1] + 1:
            out[-1] = (out[-1][0], max(out[-1][1], right))
        else:
            out.append((left, right))
    return tuple(out)


@dataclass(frozen=True)
class EncodedNetwork:
    """Each node contributes one cluster; repeated clusters remain repeated."""
    order: tuple[Hashable, ...]
    clusters: tuple[Intervals, ...]

    def __post_init__(self) -> None:
        if len(set(self.order)) != len(self.order):
            raise ValueError("Leaf labels must be distinct")
        for intervals in self.clusters:
            if normalize(intervals) != intervals:
                raise ValueError("Intervals must be normalized, disjoint and sorted")
            if any(a < 0 or b >= len(self.order) for a, b in intervals):
                raise ValueError("Interval endpoint outside the leaf order")

    @classmethod
    def from_clusters(cls, order: Sequence[Hashable], clusters: Iterable[Iterable[Hashable]]):
        """Convenience input conversion; not part of the compressed-time claim."""
        positions = {leaf: i for i, leaf in enumerate(order)}
        return cls(tuple(order), tuple(normalize((positions[x], positions[x]) for x in set(c))
                                       for c in clusters))

    def explicit(self) -> Counter:
        """Independent uncompressed oracle for tests and inspection."""
        return Counter(frozenset(self.order[i] for a, b in c for i in range(a, b + 1))
                       for c in self.clusters)


def rectangle_counts(permutation: Sequence[int], rectangles: Sequence[tuple[int, int, int, int]]) -> list[int]:
    """Offline exact counts of points (x, permutation[x]) in closed rectangles.

    Integer x-boundaries index event buckets. A Fenwick sweep takes
    O((n + Q) log(n + 1)) time and O(n + Q) space, without sorting queries.
    """
    n = len(permutation)
    if sorted(permutation) != list(range(n)):
        raise ValueError("Coordinates must form a permutation")
    events = [[] for _ in range(n)]
    for j, (a, b, c, d) in enumerate(rectangles):
        if not (0 <= a <= b < n and 0 <= c <= d < n):
            raise ValueError("Invalid rectangle")
        events[b].append((1, c, d, j))
        if a > 0:
            events[a - 1].append((-1, c, d, j))
    tree = [0] * (n + 1)
    answers = [0] * len(rectangles)

    def add(y: int) -> None:
        i = y + 1
        while i <= n:
            tree[i] += 1
            i += i & -i

    def prefix(y: int) -> int:
        result = 0
        i = y + 1
        while i > 0:
            result += tree[i]
            i -= i & -i
        return result

    for x, bucket in enumerate(events):
        add(permutation[x])
        for sign, c, d, j in bucket:
            answers[j] += sign * (prefix(d) - prefix(c - 1))
    return answers


def prefix_hashes(network: EncodedNetwork, weights: dict, modulus: int) -> list[int]:
    prefix = [0]
    for leaf in network.order:
        prefix.append((prefix[-1] + weights[leaf]) % modulus)
    return [sum(prefix[b + 1] - prefix[a] for a, b in c) % modulus
            for c in network.clusters]


def certified_trial(left: EncodedNetwork, right: EncodedNetwork, weights: dict,
                    modulus: int) -> tuple[int | None, int]:
    """Return (twice-distance, number of rectangle queries), or reject a collision."""
    if set(left.order) != set(right.order):
        raise ValueError("Networks must have the same labelled leaf set")
    if modulus <= 0:
        raise ValueError("Modulus must be positive")
    keys = [prefix_hashes(network, weights, modulus) for network in (left, right)]
    records = [(key, side, cluster) for side, network in enumerate((left, right))
               for cluster, key in zip(network.clusters, keys[side])]
    records.sort(key=lambda row: (row[0], row[1]))
    cross_checks = []
    rectangles = []
    rep_key, rep_side, rep_cluster = None, None, None
    twice, bucket_balance = 0, 0
    for key, side, cluster in records:
        if key != rep_key:
            twice += abs(bucket_balance)
            bucket_balance = 1 if side == 0 else -1
            rep_key, rep_side, rep_cluster = key, side, cluster
            continue
        bucket_balance += 1 if side == 0 else -1
        if side == rep_side:
            if cluster != rep_cluster:
                return None, 0
            continue
        # Sorting puts every left occurrence before the right ones in each bucket.
        count = sum(b - a + 1 for a, b in cluster)
        rep_count = sum(b - a + 1 for a, b in rep_cluster)
        if count != rep_count:
            return None, 0
        start = len(rectangles)
        rectangles.extend((a, b, c, d) for a, b in rep_cluster for c, d in cluster)
        cross_checks.append((start, len(rectangles), count))
    pos_right = {leaf: i for i, leaf in enumerate(right.order)}
    permutation = [pos_right[leaf] for leaf in left.order]
    counts = rectangle_counts(permutation, rectangles)
    for start, end, expected in cross_checks:
        if sum(counts[start:end]) != expected:
            return None, len(rectangles)
    return twice + abs(bucket_balance), len(rectangles)


def certified_rf(left: EncodedNetwork, right: EncodedNetwork, *, seed: int | None = None,
                 max_trials: int | None = None) -> tuple[int, dict]:
    """Las Vegas exact algorithm: retry rejected collisions, never return an estimate.

    max_trials can impose a caller's time budget. Exhausting it raises an exception;
    it never substitutes an uncertified answer. Every trial is independently seeded
    by fresh uniform leaf weights from the pseudorandom generator. The proof's tail
    bound assumes genuinely independent uniform weights, as usual.
    """
    m = len(left.clusters) + len(right.clusters)
    modulus = 1 << max(1, (max(1, 2 * m * m) - 1).bit_length())
    rng = Random(seed)
    trials = 0
    total_queries = 0
    while max_trials is None or trials < max_trials:
        trials += 1
        weights = {leaf: rng.randrange(modulus) for leaf in left.order}
        answer, queries = certified_trial(left, right, weights, modulus)
        total_queries += queries
        if answer is not None:
            return answer, {"trials": trials, "rectangle_queries": total_queries,
                            "modulus": modulus}
    raise RuntimeError("No certified answer within the requested trial budget")
