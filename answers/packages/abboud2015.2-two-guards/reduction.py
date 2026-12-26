"""Global LCS reduction on a shared alphabet.

The constants in the explicit words grow rapidly in k. Use small examples.
Each input vector is a tuple of bits recording which clauses a group satisfies.
"""

from math import prod


def frame(k):
    if k < 3:
        raise ValueError("the construction requires k >= 3")
    p = 2
    periods = [2]
    for _ in range(k - 2):
        periods.insert(0, p + 1)
        p *= p + 1
    periods.insert(0, p - 1)
    size = prod(periods)
    units = [size // a for a in periods]
    assert sum(units) == size + 1 and min(periods) > 1
    return periods, units, size


def tape(period, cells):
    return ("0" * period + "1") * cells


def allocate(frame_data, budget, extra):
    periods, units, size = frame_data
    free = budget - sum((a - 1) * n for a, n in zip(periods, extra, strict=True))
    if free < 0:
        raise ValueError("insufficient reserve")
    word = tape(size, free) + "".join(
        tape(size - v, a * n) for a, v, n in zip(periods, units, extra)
    )
    assert len(word) == budget * (size + 1) + sum(extra)
    return word


def payload(k, i, vector):
    cols = k * len(vector)
    hits = []
    for bit in vector:
        for j in range(k):
            allowed = (i > j) or (i == j and bit) or (i < j and not bit)
            hits.append(("x" if allowed else "") + "m" * cols)
    raw = "".join(hits)
    base = "f" * (cols**2 + len(vector) - 1)
    return base + raw if i == 0 else raw + base


def select(lists, D, low, equal=True):
    """Return the strings and the strict threshold for normalized lists."""
    k = len(lists)
    n = len(lists[0])
    if not n or D < 1 or any(len(row) != n for row in lists):
        raise ValueError(
            "positive uniform list size and positive length bound required"
        )
    if any(len(w) > D or set(w) - set("mxf") for row in lists for w in row):
        raise ValueError("invalid payload")
    a, v, _ = frame(k)
    budget = 2 * n * D * sum(z - 1 for z in a[1:])
    B = (k + 1) * D
    out = []
    for i, row in enumerate(lists):
        outer = tape(a[i], budget * v[i])
        inner = tape(a[i], D) if i else ""
        blocks = "".join("<" * B + inner + w + ">" * B for w in row)
        out.append(outer + (blocks * 3 if i else blocks) + outer)
    threshold = 2 * budget * sum(v) + 2 * n * D * (k - 1) + (2 * B + low) * n
    if equal:
        length = max(map(len, out))
        out = [s.ljust(length, "#") for s in out]
    return out, threshold


def reduce_cover(rows):
    """One vector per choice in each group, with a common positive dimension."""
    k = len(rows)
    d = len(rows[0][0])
    if not d or any(len(x) != d for row in rows for x in row):
        raise ValueError("inconsistent or zero dimension")
    m = k * d
    low = m * m + d - 1
    lists = [[payload(k, i, x) for x in row] for i, row in enumerate(rows)]
    return select(lists, m * m + m + low, low)


def grouped_cnf(k, variables, clauses):
    """Partition the variables cyclically. Literals are nonzero signed indices."""
    if k < 3 or variables < 0 or not clauses:
        raise ValueError(
            "expected k >= 3, nonnegative variable count and nonempty formula"
        )
    if any(not (1 <= abs(x) <= variables) for c in clauses for x in c):
        raise ValueError("literal outside variable range")
    width = (variables + k - 1) // k
    groups = []
    for i in range(k):
        row = []
        for bits in range(1 << width):
            row.append(
                tuple(
                    any(
                        (abs(x) - 1) % k == i
                        and ((bits >> ((abs(x) - 1) // k)) & 1) == (x > 0)
                        for x in c
                    )
                    for c in clauses
                )
            )
        groups.append(row)
    return groups
