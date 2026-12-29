"""Exact rooted hardwired multiset RF. Vertices are integers in topological order."""
from fractions import Fraction
from itertools import groupby
from native import native_intervals


def runs(intervals):
    """Sorted disjoint half-open intervals, with adjacent intervals coalesced."""
    result = []
    for left, right in intervals:
        if result and left <= result[-1][1]:
            result[-1] = (result[-1][0], max(right, result[-1][1]))
        else:
            result.append((left, right))
    return result


def encode(children, leaves):
    """Return a native leaf order and the maximal interval rows."""
    order, rows = native_intervals(children, leaves)
    return order, [runs(row) for row in rows]


def moment_rows(native_order, rows, ranks, degree):
    """Sums of powers of common ranks, using prefixes in the native order."""
    prefixes = [[0] for _ in range(degree + 1)]
    for taxon in native_order:
        rank = ranks[taxon]
        power = 1
        for prefix in prefixes:
            prefix.append(prefix[-1] + power)
            power *= rank
    for row in rows:
        yield tuple(sum(prefix[hi] - prefix[lo] for lo, hi in row)
                    for prefix in prefixes)


def radix_signatures(entries, degree, n):
    """Stable counting sort with O(log n)-bit digits, also for large multiplicities."""
    bits = max(1, n.bit_length() - 1)
    base = 1 << bits
    for j in reversed(range(degree + 1)):
        for shift in range(0, (n ** (j + 1)).bit_length(), bits):
            buckets = [[] for _ in range(base)]
            for key, side in entries:
                digit = (key[j] >> shift) & (base - 1)
                buckets[digit].append((key, side))
            entries = [entry for bucket in buckets for entry in bucket]
    return entries


def distance(first, second):
    """Inputs are (children, leaf_labels). Return the exact half-integer RF."""
    left_order, left = encode(*first)
    right_order, right = encode(*second)
    if max(map(len, right)) < max(map(len, left)):
        left_order, right_order = right_order, left_order
        left, right = right, left
    ranks = {label: i for i, label in enumerate(left_order)}
    for label in right_order:
        if label not in ranks:
            ranks[label] = len(ranks)
    degree = 2 * max(map(len, left))
    entries = [(key, 0) for key in moment_rows(left_order, left, ranks, degree)]
    entries.extend((key, 1) for key in moment_rows(right_order, right, ranks, degree))
    entries = radix_signatures(entries, degree, len(ranks))
    common = 0
    for _, group in groupby(entries, key=lambda item: item[0]):
        counts = [0, 0]
        for _, side in group:
            counts[side] += 1
        common += min(counts)
    return Fraction(len(left) + len(right) - 2 * common, 2)
