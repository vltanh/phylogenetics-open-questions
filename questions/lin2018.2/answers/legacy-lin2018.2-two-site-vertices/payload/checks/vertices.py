"""Exact, duplicate-free ordinary vertices of a symmetric two-site FW set.

Reduced coordinates are (t, x_1, ..., x_k), with 0 < p_i < L. Arithmetic
uses Fraction; generator memory is O(k), excluding the emitted coordinates.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product


def vertices(levels, length):
    p = tuple(map(Fraction, levels))
    L = Fraction(length)
    if L <= 0 or any(not 0 < a < L for a in p):
        raise ValueError("Require L > 0 and every middle level strictly between 0 and L")
    k = len(p)
    yield (Fraction(0),) * (k + 1)
    yield (L,) + p
    layers = defaultdict(list)
    for i, a in enumerate(p):
        layers[a].append((i, True))
        layers[L - a].append((i, False))
    for t, clauses in sorted(layers.items()):
        lo = tuple(max(Fraction(0), t - L + a) for a in p)
        hi = tuple(min(t, a) for a in p)
        prefix = {}
        for i, bit in clauses:
            # A block consists of masks whose FIRST satisfied clause is this one.
            if i in prefix and prefix[i] != bit:
                continue
            fixed = dict(prefix)
            fixed[i] = bit
            free = [j for j in range(k) if j not in fixed]
            for bits in product((False, True), repeat=len(free)):
                mask = dict(fixed)
                mask.update(zip(free, bits))
                yield (t,) + tuple(hi[j] if mask[j] else lo[j] for j in range(k))
            if i in prefix:
                # The opposite earlier clause already fixed this variable:
                # falsifying the current clause leaves no remaining masks.
                break
            prefix[i] = not bit


def two_site_vertices(u, v):
    """Return gauge representatives with x_a=u_a, for a minimum of v-u."""
    u, v = tuple(map(Fraction, u)), tuple(map(Fraction, v))
    if len(u) != len(v) or not u:
        raise ValueError("Two nonempty observations of equal length are required")
    d = tuple(b - a for a, b in zip(u, v))
    low, high = min(d), max(d)
    if low == high:
        yield u
        return
    p = tuple(a - low for a in d)
    L = high - low
    middle = [i for i, a in enumerate(p) if 0 < a < L]
    for z in vertices([p[i] for i in middle], L):
        x = [Fraction(0) if a == 0 else z[0] for a in p]
        for i, value in zip(middle, z[1:]):
            x[i] = value
        yield tuple(a + b for a, b in zip(u, x))


def caterpillars(n):
    """Positive, fully resolved opposite caterpillars with sharp vertex count."""
    if n < 3:
        raise ValueError("At least three taxa are required")
    edges = tuple((i, j) for i in range(n) for j in range(i + 1, n))
    scale = 4 * 5**n
    u = tuple(5**j for i, j in edges)
    v = tuple(scale * 5**(n - 1 - i) for i, j in edges)
    return edges, u, v


def tropical_distance(u, v):
    d = tuple(a - b for a, b in zip(u, v))
    return max(d) - min(d)
