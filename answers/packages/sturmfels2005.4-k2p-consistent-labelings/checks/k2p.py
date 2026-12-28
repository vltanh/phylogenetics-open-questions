#!/usr/bin/env python3
"""Exact algorithms for K2P edge labelings.

Trees are None (one ordinary leaf and its stem) or (left, right). Labels are
0, 1, 2; Klein-four group elements are 0, 1, 2, 3 with XOR as addition.
A raw edge labeling is a label at a leaf, or (stem_label, left_raw, right_raw).
All counts use Python integers. No floating-point arithmetic is used.
"""

from functools import lru_cache
from itertools import product


PAIRS = {
    0: ((0, 0), (1, 1), (2, 2)),
    1: ((0, 1), (1, 0), (2, 2)),
    2: ((0, 2), (1, 2), (2, 0), (2, 1)),
}


def label(g):
    return g if g < 2 else 2


def top(tree, raw):
    return raw if tree is None else raw[0]


@lru_cache(maxsize=None)
def leaves(tree):
    return 1 if tree is None else leaves(tree[0]) + leaves(tree[1])


def image(tree, states):
    """Original leaf-group-sum map; return (group sum, edge labels)."""
    if len(states) != leaves(tree) or any(g not in range(4) for g in states):
        raise ValueError("wrong number of states or non-Klein-four state")
    position = 0

    def visit(t):
        nonlocal position
        if t is None:
            g = states[position]
            position += 1
            return g, label(g)
        gl, xl = visit(t[0])
        gr, xr = visit(t[1])
        return gl ^ gr, (label(gl ^ gr), xl, xr)

    return visit(tree)


def local(tree, raw):
    """Check all ten allowed oriented triples."""
    if tree is None:
        return raw in (0, 1, 2)
    a, xl, xr = raw
    l, r = tree
    return (
        a in PAIRS
        and (top(l, xl), top(r, xr)) in PAIRS[a]
        and local(l, xl)
        and local(r, xr)
    )


def joins(tree, raw):
    if tree is None:
        return 0
    _, xl, xr = raw
    l, r = tree
    return joins(l, xl) + joins(r, xr) + int(top(l, xl) == top(r, xr) == 2)


def star_endpoints(tree, raw):
    if tree is None:
        return int(raw == 2)
    return star_endpoints(tree[0], raw[1]) + star_endpoints(tree[1], raw[2])


def fibre_size(tree, raw):
    if not local(tree, raw):
        return 0
    return 1 << (joins(tree, raw) + int(top(tree, raw) == 2))


@lru_cache(maxsize=None)
def root_counts(tree):
    if tree is None:
        return (1, 1, 1)
    cl, cr = map(root_counts, tree)
    return tuple(sum(cl[b] * cr[c] for b, c in PAIRS[a]) for a in range(3))


def count(tree):
    return sum(root_counts(tree))


def number(n):
    """Count for n unrooted leaves, with n >= 1."""
    if n < 1:
        raise ValueError("n must be positive")
    a, b = 1, 3
    for _ in range(n - 1):
        a, b = b, 4 * b - 2 * a
    return a


def rank_root(tree, raw):
    """Rank among labelings with the same stem label."""
    if not local(tree, raw):
        raise ValueError("inconsistent labeling")

    def visit(t, x):
        if t is None:
            return 0
        a, xl, xr = x
        l, r = t
        b, c = top(l, xl), top(r, xr)
        cl, cr = root_counts(l), root_counts(r)
        offset = 0
        for d, e in PAIRS[a]:
            if (d, e) == (b, c):
                return offset + visit(l, xl) * cr[c] + visit(r, xr)
            offset += cl[d] * cr[e]
        raise AssertionError("local check and pair table disagree")

    return visit(tree, raw)


def rank(tree, raw):
    a = top(tree, raw)
    return sum(root_counts(tree)[:a]) + rank_root(tree, raw)


def unrank_root(tree, a, index):
    if a not in (0, 1, 2) or not 0 <= index < root_counts(tree)[a]:
        raise ValueError("rank out of range")
    if tree is None:
        return a
    l, r = tree
    cl, cr = root_counts(l), root_counts(r)
    for b, c in PAIRS[a]:
        block = cl[b] * cr[c]
        if index < block:
            i, j = divmod(index, cr[c])
            return (a, unrank_root(l, b, i), unrank_root(r, c, j))
        index -= block
    raise AssertionError("bad count table")


def unrank(tree, index):
    if not 0 <= index < count(tree):
        raise ValueError("rank out of range")
    for a, block in enumerate(root_counts(tree)):
        if index < block:
            return unrank_root(tree, a, index)
        index -= block
    raise AssertionError("bad count table")


def one_lift(tree, raw, stem_state=None, choices=None):
    """Return actual ordinary-leaf group states realizing raw.

    The caller may prescribe either representative of stem label 2. Optional
    bits choose the lower group bit at each join vertex, in preorder. Unused
    choices are the caller's responsibility; the default picks 0 everywhere.
    """
    if not local(tree, raw):
        raise ValueError("inconsistent labeling")
    if stem_state is None:
        stem_state = top(tree, raw)
    if stem_state not in range(4) or label(stem_state) != top(tree, raw):
        raise ValueError("stem state has wrong label")
    choices = iter(choices) if choices is not None else None
    result = []

    def visit(t, x, g):
        if t is None:
            result.append(g)
            return
        l, r = t
        _, xl, xr = x
        b, c = top(l, xl), top(r, xr)
        if b == c == 2:
            bit = next(choices) if choices is not None else 0
            if bit not in (0, 1):
                raise ValueError("a choice must be a bit")
            gl, gr = 2 + bit, (2 + bit) ^ g
        elif b == 2:
            gl, gr = g ^ c, c
        else:
            gl, gr = b, g ^ b
        visit(l, xl, gl)
        visit(r, xr, gr)

    visit(tree, raw, stem_state)
    return tuple(result)


@lru_cache(maxsize=None)
def tree_shapes(m):
    """Every unordered rooted full-binary shape with m ordinary leaves."""
    if m == 1:
        return (None,)
    found = set()
    for k in range(1, m):
        for l, r in product(tree_shapes(k), tree_shapes(m - k)):
            found.add(tuple(sorted((l, r), key=repr)))
    return tuple(sorted(found, key=repr))


def raw_labelings(tree):
    """Independent brute-force raw-edge enumerator, including illegal labels."""
    if tree is None:
        yield from range(3)
    else:
        l, r = tree
        for a, xl, xr in product(range(3), raw_labelings(l), raw_labelings(r)):
            yield (a, xl, xr)


if __name__ == "__main__":
    for n in range(2, 13):
        print(n, number(n))
