"""Exact affine run-opening correction for two boundary profiles.

Each row is a (left_age, right_age, integer_weight) triple.
"""
from bisect import bisect_left


def sweep(sources, targets):
    pos = 0
    seen = 0
    count = 0
    for _, right, weight in targets:
        while pos < len(sources) and sources[pos][1] < right:
            seen += sources[pos][2]
            pos += 1
        count += seen * weight
    return count


def split(rows, mid):
    low, high = [], []
    for row in rows:
        (low if row[0] < mid else high).append(row)
    return low, high


def directed(depth, lo, xs, ys):
    if depth == 0 or not xs or not ys:
        return 0
    mid = lo + (1 << (depth - 1))
    xlow, xhigh = split(xs, mid)
    ylow, yhigh = split(ys, mid)
    return (directed(depth - 1, lo, xlow, ylow)
            + directed(depth - 1, mid, xhigh, yhigh)
            + sweep(xlow, yhigh))


def profile_join(xs, ys):
    ages = sorted(u for u, _, _ in [*xs, *ys])
    levels = [u for i, u in enumerate(ages) if i == 0 or ages[i - 1] != u]
    def prepare(rows):
        return sorted(((bisect_left(levels, u), v, w) for u, v, w in rows), key=lambda r: r[1])
    a, b = prepare(xs), prepare(ys)
    depth = (len(levels) - 1).bit_length() if levels else 0
    return directed(depth, 0, a, b) + directed(depth, 0, b, a)


def one_column_join(xs, ys):
    """Rows (present, previous_age, weight) supplied in nondecreasing previous_age."""
    def prepare(rows):
        return [(int(not present), age, weight) for present, age, weight in rows]
    a, b = prepare(xs), prepare(ys)
    return directed(1, 0, a, b) + directed(1, 0, b, a)
