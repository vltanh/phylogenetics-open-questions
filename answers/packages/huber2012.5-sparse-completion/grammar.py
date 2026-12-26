"""Canonical expressions for rooted 1-nested networks with integer leaf labels."""
from functools import cache
from itertools import combinations, product


def tip(x):
    return ("t", x)


def bridge(tree):
    return (("b", tree),) if tree else ()


def union(f, g):
    return tuple(sorted(f + g))


def root(f):
    if not f:
        return ()
    if len(f) == 1 and f[0][0] == "b":
        return f[0][1]
    return ("n", f)


def cons(f, seq=()):
    return ((f,) if f else ()) + seq


def sides(a, b=()):
    return tuple(sorted(s for s in (a, b) if s))


def chain(seq):
    tree = ()
    for f in reversed(seq):
        tree = root(union(f, bridge(tree)))
    return tree


def cycle(bottom, arms):
    if not bottom:
        return tuple(sorted(("b", chain(s)) for s in arms))
    if not arms:
        return bridge(root(bottom))
    return (("c", bottom, arms),)


def join(op, a, b=()):
    if op == "bridge":
        return bridge(a)
    if op == "list":
        return cons(a, b)
    if op == "sides":
        return sides(a, b)
    if op not in ("Nsum", "Fsum", "Ngall", "Fgall", "Ugall"):
        raise ValueError(op)
    f = union(a, b) if op.endswith("sum") else cycle(a, b)
    return root(f) if op.startswith("N") else f


def relabel(tree, keep):
    """The partial map keep deletes missing labels and renames the others."""
    def forest(f):
        out = ()
        for unit in f:
            if unit[0] == "b":
                g = bridge(visit(unit[1]))
            else:
                arms = [tuple(z for v in seq if (z := forest(v))) for seq in unit[2]]
                g = cycle(forest(unit[1]), sides(*arms))
            out = union(out, g)
        return out

    def visit(t):
        if t[0] == "t":
            return tip(keep[t[1]]) if t[1] in keep else ()
        return root(forest(t[1]))

    return visit(tree)


def labels(t):
    if not t:
        return ()
    if t[0] == "t":
        return (t[1],)
    children = t[1:] if isinstance(t[0], str) else t
    return tuple(x for child in children for x in labels(child))


def rules(sort, taxa):
    """Yield the constructor and its nonempty children in canonical order."""
    if sort in ("F", "U"):
        yield "bridge", (("N", taxa),)
    if sort == "L":
        yield "list", (("F", taxa),)
    if sort == "S":
        yield "sides", (("L", taxa),)
    for size in range(1, len(taxa)):
        for subset in combinations(sorted(taxa), size):
            a = frozenset(subset)
            b = taxa - a
            if sort in ("N", "F", "U"):
                yield sort + "gall", (("F", a), ("S", b))
            if sort in ("N", "F") and min(a) < min(b):
                yield sort + "sum", (("U", a), ("F", b))
            if sort == "S" and min(a) < min(b):
                yield "sides", (("L", a), ("L", b))
            if sort == "L":
                yield "list", (("F", a), ("L", b))


@cache
def enumerate_terms(sort, taxa):
    if sort == "N" and len(taxa) == 1:
        return (tip(min(taxa)),)
    return tuple(join(op, *args) for op, parts in rules(sort, taxa)
                 for args in product(*(enumerate_terms(*p) for p in parts)))


@cache
def singleton(sort, x):
    term, = enumerate_terms(sort, frozenset([x]))
    return term


@cache
def domain(sort):
    # A cycle unit can leave a forest of bridges after the bottom vanishes.
    return enumerate_terms("F" if sort == "U" else sort, frozenset([0, 1]))
