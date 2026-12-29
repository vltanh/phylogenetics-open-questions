"""Canonical rooted binary level-1 networks. Only the Python standard library is used."""
from functools import cache
from itertools import combinations, product


def tip(label):
    return (0, label)


def fork(a, b):
    if a is None or b is None:
        return a or b
    return (1, *sorted((a, b)))


def chain(side):
    result = None
    for subnet in reversed(side):
        result = fork(subnet, result)
    return result


def gall(bottom, left, right):
    left = tuple(n for n in left if n is not None)
    right = tuple(n for n in right if n is not None)
    if bottom is None:
        return fork(chain(left), chain(right))
    if not left and not right:
        return bottom
    return (2, bottom, *sorted((left, right)))


def rewrite(net, leaf):
    if net[0] == 0:
        return leaf(net[1])
    if net[0] == 1:
        return fork(rewrite(net[1], leaf), rewrite(net[2], leaf))
    return gall(rewrite(net[1], leaf), [rewrite(v, leaf) for v in net[2]],
                [rewrite(v, leaf) for v in net[3]])


@cache
def restrict(net, taxa):
    return rewrite(net, lambda x: tip(x) if x in taxa else None)


def paste(outer, inner, shared):
    return rewrite(outer, lambda x: inner if x == shared else tip(x))


def subsets(taxa):
    for size in range(1, len(taxa) + 1):
        for s in combinations(taxa, size):
            yield frozenset(s)


@cache
def sequences(taxa):
    if not taxa:
        return ((),)
    return tuple((n,) + rem for s in subsets(taxa) for n in networks(s)
                 for rem in sequences(taxa-s))


@cache
def networks(taxa):
    if len(taxa) == 1:
        return (tip(next(iter(taxa))),)
    result = set()
    for s in subsets(taxa):
        rem = taxa - s
        if not rem:
            continue
        for a, b in product(networks(s), networks(rem)):
            result.add(fork(a, b))
        for bottom, side in product(networks(s), sequences(rem)):
            for k in range(len(side)+1):
                result.add(gall(bottom, side[:k], side[k:]))
    return tuple(sorted(result))
