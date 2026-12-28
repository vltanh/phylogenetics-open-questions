"""Exact sparse neutral boundary-mutation PoMo and alphabet coarsening.

No third-party dependencies. Rates and comparisons use fractions.Fraction.
"""
from fractions import Fraction


def generator(q, N):
    """Return (states, sparse rows) for the accessible symmetric-support lift.

    State tuples are allele-count vectors. q diagonals are ignored. Every
    supported undirected edge gets N-1 polymorphic states, including zero-time
    unreachable states is deliberately avoided. Requires symmetric support.
    """
    if N < 2:
        raise ValueError("N must be at least two")
    k = len(q)
    if any(len(row) != k for row in q):
        raise ValueError("q must be square")
    q = [[Fraction(v) for v in row] for row in q]
    if any(q[a][b] < 0 for a in range(k) for b in range(k) if a != b):
        raise ValueError("off-diagonal rates must be nonnegative")
    if any((q[a][b] > 0) != (q[b][a] > 0) for a in range(k) for b in range(k)):
        raise ValueError("symmetric support is required")
    def population(a, b, i):
        x = [0] * k
        x[a] += N - i
        x[b] += i
        return tuple(x)
    fixed = [population(a, a, 0) for a in range(k)]
    edges = [(a, b) for a in range(k) for b in range(a+1, k) if q[a][b] > 0]
    states = fixed + [population(a, b, i) for a, b in edges for i in range(1, N)]
    rows = {x: {} for x in states}
    def add(x, y, r):
        rows[x][y] = rows[x].get(y, Fraction(0)) + r
    for a, b in edges:
        add(fixed[a], population(a, b, 1), N*q[a][b])
        add(fixed[b], population(a, b, N-1), N*q[b][a])
        for i in range(1, N):
            x = population(a, b, i)
            r = Fraction(i*(N-i), N)
            add(x, population(a, b, i-1), r)
            add(x, population(a, b, i+1), r)
    for x in states:
        rows[x][x] = -sum(rows[x].values(), Fraction(0))
    return states, rows


def project(x, partition):
    """Aggregate fine allele counts by integer block label."""
    out = [0] * (max(partition)+1)
    for a, n in enumerate(x):
        out[partition[a]] += n
    return tuple(out)


def projected_rows(states, rows, partition):
    result = {}
    for x in states:
        row = {}
        for y, r in rows[x].items():
            z = project(y, partition)
            row[z] = row.get(z, Fraction(0)) + r
        result[x] = {z: r for z, r in row.items() if r != 0}
    return result


def lumpability_witness(states, rows, partition):
    """None iff exact row-sum strong lumpability holds; otherwise a witness."""
    projected = projected_rows(states, rows, partition)
    representatives = {}
    for x in states:
        z = project(x, partition)
        if z not in representatives:
            representatives[z] = x
            continue
        y = representatives[z]
        for target in projected[x].keys() | projected[y].keys():
            rx = projected[x].get(target, Fraction(0))
            ry = projected[y].get(target, Fraction(0))
            if rx != ry:
                return {'x': x, 'y': y, 'observation': z, 'target': target,
                        'x_rate': rx, 'y_rate': ry}
    return None


def criterion(q, partition):
    """The exact theorem: base mutation lumpability and closed internal blocks."""
    k = len(q)
    blocks = sorted(set(partition))
    q = [[Fraction(v) for v in row] for row in q]
    coarse = {(a, d): sum((q[a][b] for b in range(k) if partition[b] == d), Fraction(0))
              for a in range(k) for d in blocks}
    mutation = all(coarse[a, d] == coarse[b, d]
                   for a in range(k) for b in range(k)
                   if partition[a] == partition[b]
                   for d in blocks if d != partition[a])
    internal_classes = {partition[a] for a in range(k) for b in range(k)
                        if a != b and q[a][b] > 0 and partition[a] == partition[b]}
    closed = all(coarse[a, d] == 0 for a in range(k)
                 if partition[a] in internal_classes for d in blocks if d != partition[a])
    return mutation and closed


def partitions(k):
    """Canonical set partitions, as restricted growth strings."""
    if k == 0:
        yield ()
        return
    def extend(prefix):
        if len(prefix) == k:
            yield tuple(prefix)
        else:
            for c in range(max(prefix)+2):
                yield from extend(prefix+[c])
    yield from extend([0])
