"""Exhaustive rooted binary topology panels with fixed leaf labels."""

from itertools import combinations


def priority(row):
    return row[-1], len(row), row


def canonical(shape, n):
    """Use the last n vertices as named tips, with all other names free."""
    tips = range(len(shape) - n, len(shape))

    def visit(index, remaining, prefix):
        def code(x):
            return tuple(sorted(index[u] for u in shape[x]))

        if not remaining:
            return prefix + tuple(code(x) for x in tips)
        ready = [(priority(code(x)), x) for x in remaining if all(u in index for u in shape[x])]
        first = min(ready)[0]
        return min(visit({**index, x: len(index)}, remaining - {x}, prefix + (code(x),))
                   for rank, x in ready if rank == first)

    return visit({0: 0}, set(range(1, tips.start)), ((),))


def binary_topologies(n, h):
    """Generate simple binary rooted networks with n labelled tips and h hybrids.

    A row is the tuple of parent indices. The root has index zero. The final
    n vertices, in taxon order, are the tips. Reticulation stacks and shortcuts
    are allowed. Every vertex is ancestral to a sampled tip.
    """
    if type(n) is not int or n < 2 or type(h) is not int or h < 0:
        raise ValueError("expected n >= 2 and h >= 0")

    def spend(slots, parents):
        return tuple(cap - int(i in parents) for i, cap in enumerate(slots))

    def tips(slots, shape):
        if not any(slots):
            if canonical(shape, n) == shape:
                yield shape
            return
        for i, cap in enumerate(slots):
            if cap:
                yield from tips(spend(slots, (i,)), shape + ((i,),))

    def recurse(slots, shape, ordinary, hybrids, last):
        if not ordinary and not hybrids:
            if sum(slots) != n:
                raise ArithmeticError("incorrect number of leaf positions")
            yield from tips(slots, shape)
            return
        free = tuple(i for i, cap in enumerate(slots) if cap)
        for width, count in ((1, ordinary), (2, hybrids)):
            if count:
                for row in combinations(free, width):
                    key = priority(row)
                    if key >= last:
                        yield from recurse(spend(slots, row) + (3 - width,), shape + (row,),
                                           ordinary - (width == 1), hybrids - (width == 2), key)

    yield from recurse((2,), ((),), n + h - 2, h, ())


def panel(n, hmax):
    """Enumerate all rooted binary candidates up to a reticulation bound."""
    if type(hmax) is not int or hmax < 0:
        raise ValueError("expected a nonnegative reticulation bound")
    for h in range(hmax + 1):
        yield from binary_topologies(n, h)
