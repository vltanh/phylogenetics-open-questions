"""Unweighted complete single-copy genes for binary data arrangement."""
from fractions import Fraction
from itertools import permutations, product
from math import perm


def match(n, t, start):
    """The round indexed by t has its fixed vertex paired with t."""
    def pair(x, y):
        return tuple(sorted((start + x, start + y)))
    return [pair(n - 1, t)] + [
        pair((t - i) % (n - 1), (t + i) % (n - 1))
        for i in range(1, n // 2)
    ]


def units(n, t, u, shift, side, flip):
    left = match(n, t, 0)
    right = match(n, u, n)
    for i, a in enumerate(left):
        b = right[(i + shift) % len(left)]
        cherry, rest = (b, a) if side else (a, b)
        yield ((cherry, rest[flip]), rest[1 - flip])


def orders(m):
    for first in permutations(range(m), 5):
        if first[0] > first[1]:
            continue
        tail = tuple(i for i in range(m) if i not in first)
        for j in range(len(tail)):
            yield first + tail[j:] + tail[:j]


def spine(items):
    it = iter(items)
    tree = next(it)
    for branch in it:
        tree = tree, branch
    return tree


def signal(n, u, v):
    return spine([u, v, n] + [x for x in range(2 * n) if x not in (u, v, n)])


def choices(n):
    return product(range(n - 1), range(n - 1), range(n // 2), range(2), range(2))


def profile(n, edges):
    """Stream nested tuples, using labels 0 through n-1 for the guest."""
    if n < 1024 or n & (n - 1):
        raise ValueError("Use a padded power of two of at least 1024")
    seen = set()
    for a, b in edges:
        u, v = sorted((a, b))
        if not 0 <= u < v < n or (u, v) in seen:
            raise ValueError("Expected a simple guest graph on range(n)")
        seen.add((u, v))
        yield signal(n, u, v)
    for spec in choices(n):
        blocks = list(units(n, *spec))
        for order in orders(len(blocks)):
            yield spine(blocks[i] for i in order)


def background_count(n):
    m = n // 2
    return 2 * (n - 1)**2 * m * perm(m, 5) * (m - 5)


def threshold(n, edge_count, k):
    if n < 1024 or n & (n - 1):
        raise ValueError("Use a padded power of two of at least 1024")
    h = n.bit_length() - 1
    if not 0 <= k <= 2 * h * edge_count:
        raise ValueError("Arrangement threshold outside the reduction range")
    total = 2 * n
    w = background_count(n)
    c = Fraction(1, 4 * (n - 1))
    value = (1 + c) * total * (h + 1) - c * total * (total - 1) - 2 * (total - 1)
    offset = edge_count * (total * (h + 1) - 2 * (total - 1) - (h + 1))
    assert (w * value).denominator == 1
    return int(w * value) + offset + k // 2
