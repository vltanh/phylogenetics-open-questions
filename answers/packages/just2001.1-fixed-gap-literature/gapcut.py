"""Cubic Max-Cut instances for the Just and Della Vedova letter scores."""

from fractions import Fraction
from itertools import combinations


def blocks(n, g):
    """Return edge and mirror widths for a positive minimum tariff g."""
    b = 2 * Fraction(g) * n / 3
    if b <= 0 or b.denominator != 1:
        raise ValueError("use disjoint copies to make 2*g*n/3 a positive integer")
    return int(b), 3*int(b)


def words(n, edges, g, d):
    """Construct equal-length words for a cubic graph on range(n)."""
    if n <= 0 or d < 1 or not isinstance(d, int):
        raise ValueError("expected positive n and d")
    edges = [tuple(sorted(e)) for e in edges]
    if len(set(edges)) != len(edges) or any(not 0 <= i < j < n for i, j in edges):
        raise ValueError("expected a simple graph")
    if any(sum(i in e for e in edges) != 3 for i in range(n)):
        raise ValueError("expected degree three")
    b, m = blocks(n, g)
    length = (d+1)*(b*len(edges) + m*n)
    data = [bytearray(b"C"*length) for _ in range(2*n)]
    t = 0
    for i, j in edges + [(i, i+n) for i in range(n)]:
        for _ in range(b if j < n else m):
            data[i][t] = ord("A")
            data[j][t] = ord("T")
            t += d+1
    return [row.decode() for row in data]


def benchmark(data, cut, d):
    if len(data) != 2*len(cut):
        raise ValueError("missing vertex or mirror")
    flags = list(cut) + [not z for z in cut]
    return ["-"*d+s if flag else s+"-"*d for s, flag in zip(data, flags)]


def uncut(edges, cut):
    return sum(cut[i] == cut[j] for i, j in edges)


def decode(edges, supports):
    """Try each occupied-column set as one side of the cut."""
    n = len(supports)//2
    if n == 0 or len(supports) != 2*n:
        raise ValueError("expected a nonempty list of vertex and mirror supports")
    return min(([a == s for s in supports[:n]] for a in supports),
               key=lambda z: uncut(edges, z))


def score(alignment, h):
    """Project each unordered pair and charge maximal one-sided runs."""
    value = 0
    for x, y in combinations(alignment, 2):
        active = None
        length = 0
        for a, b in zip(x, y, strict=True):
            if a == b == "-":
                continue
            side = 0 if a == "-" else 1 if b == "-" else None
            if side != active:
                if length:
                    value += h(length)
                active, length = side, 0
            if side is None:
                value += (a, b) in {("A", "T"), ("T", "A")}
            else:
                length += 1
        if length:
            value += h(length)
    return value
