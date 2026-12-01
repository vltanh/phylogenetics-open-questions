"""Exact rooted hardwired multiset RF. Vertices are integers in topological order."""
from fractions import Fraction
from heapq import merge
from itertools import groupby


def runs(intervals):
    """Sorted disjoint half-open intervals, with adjacent intervals coalesced."""
    result = []
    for left, right in intervals:
        if result and left <= result[-1][1]:
            result[-1] = (result[-1][0], max(right, result[-1][1]))
        else:
            result.append((left, right))
    return result


def union_rows(rows, size):
    """Cover native intervals in a sparse binary segment tree."""
    # None denotes empty, True denotes full, and a pair denotes a mixed node.
    def cover(node, lo, hi, start, end):
        if node is True or end <= lo or hi <= start:
            return node
        if start <= lo and hi <= end:
            return True
        left, right = node if node is not None else (None, None)
        mid = (lo + hi) // 2
        left = cover(left, lo, mid, start, end)
        right = cover(right, mid, hi, start, end)
        return True if left is True and right is True else (left, right)

    root = None
    for row in rows:
        for start, end in row:
            root = cover(root, 0, size, start, end)
    pieces = []
    stack = [(root, 0, size)]
    while stack:
        node, lo, hi = stack.pop()
        if node is True:
            pieces.append((lo, hi))
        elif node is not None:
            mid = (lo + hi) // 2
            stack.extend([(node[1], mid, hi), (node[0], lo, mid)])
    return runs(pieces)


def encode(children, leaves):
    """leaves[v] is the unique taxon label on sink v."""
    if not children or set(leaves) != {v for v, row in enumerate(children) if not row}:
        raise ValueError("Label each sink of a nonempty network")
    if len(set(leaves.values())) != len(leaves):
        raise ValueError("Leaf labels must be distinct within each network")
    for v, row in enumerate(children):
        if any(w <= v or w >= len(children) for w in row) or len(row) != len(set(row)):
            raise ValueError("Supply a simple DAG in topological order")
    stack = [0]
    visited = set()
    order = []
    while stack:
        v = stack.pop()
        if v in visited:
            continue
        visited.add(v)
        if v in leaves:
            order.append(leaves[v])
        stack.extend(reversed(children[v]))
    if len(visited) != len(children):
        raise ValueError("Every vertex must be reachable from root 0")
    positions = {label: i for i, label in enumerate(order)}
    clusters = [None] * len(children)
    for v in reversed(range(len(children))):
        if v in leaves:
            i = positions[leaves[v]]
            clusters[v] = [(i, i + 1)]
        elif len(children[v]) <= 2:
            clusters[v] = runs(merge(*(clusters[w] for w in children[v])))
        else:
            clusters[v] = union_rows((clusters[w] for w in children[v]), len(order))
    return order, clusters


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
