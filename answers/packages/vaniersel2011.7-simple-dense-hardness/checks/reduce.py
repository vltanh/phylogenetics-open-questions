"""Trees have distinct integer leaves and unordered binary forks."""

from functools import cache
from itertools import combinations


@cache
def leaves(t):
    return frozenset([t]) if isinstance(t, int) else leaves(t[0]) | leaves(t[1])


def node(a, b):
    return (a, b) if min(leaves(a)) < min(leaves(b)) else (b, a)


@cache
def clades(t):
    if isinstance(t, int):
        return frozenset([leaves(t)])
    return clades(t[0]) | clades(t[1]) | {leaves(t)}


def restrict(t, S):
    if not leaves(t) & S:
        return None
    if leaves(t) <= S:
        return t
    a, b = [restrict(k, S) for k in t]
    if a is None:
        return b
    if b is None:
        return a
    return node(a, b)


def graft(t, leaf, replacement):
    if t == leaf:
        return replacement
    if isinstance(t, int):
        return t
    return node(graft(t[0], leaf, replacement), graft(t[1], leaf, replacement))


def rename(t, mapping):
    if isinstance(t, int):
        return mapping[t]
    return node(*(rename(k, mapping) for k in t))


def shared_proper(a, b):
    return {s for s in clades(a) & clades(b) if 1 < len(s) < len(leaves(a))}


def factors(a, b):
    common = shared_proper(a, b)
    if not common:
        return [(a, b)]
    s = min(common, key=lambda g: (len(g), sorted(g)))
    outside = (leaves(a) - s) | {min(s)}
    return factors(restrict(a, s), restrict(b, s)) + factors(
        restrict(a, outside), restrict(b, outside)
    )


def convert(a, b, m=1, *, exact=True):
    """Stack prime factors and enforce primeness by attaching fresh leaves."""
    if len(leaves(a)) < 2:
        raise ValueError("at least two leaves are required")
    if m < 1 or leaves(a) != leaves(b):
        raise ValueError("need a positive multiplicity and equal taxon sets")
    parts = factors(a, b) * m
    nxt = 0
    A = B = join = None
    for u, v in parts:
        mapping = {x: nxt + i for i, x in enumerate(sorted(leaves(u)))}
        if join is not None:
            mapping[min(mapping)] = join
        nxt += len(mapping)
        u, v = rename(u, mapping), rename(v, mapping)
        if join is None:
            A, B = u, v
        else:
            A, B = graft(A, join, u), graft(B, join, v)
        join = min(leaves(u))
    marked = graft(B, join, node(join, nxt))
    if exact:
        return node(nxt, node(nxt + 1, A)), node(nxt + 1, marked)
    return node(A, nxt), marked


def triplets(t):
    out = set()
    for c in clades(t):
        for a, b in combinations(sorted(c), 2):
            out.update((a, b, z) for z in leaves(t) - c)
    return out


@cache
def hybrid(a, b):
    """Collapse a shared cherry for free or minimize over paid deletions."""
    if a == b:
        return 0
    common = [s for s in clades(a) & clades(b) if len(s) == 2]
    X = leaves(a)
    if common:
        keep = X - {min(common[0])}
        return hybrid(restrict(a, keep), restrict(b, keep))
    return 1 + min(hybrid(restrict(a, X - {x}), restrict(b, X - {x})) for x in X)
