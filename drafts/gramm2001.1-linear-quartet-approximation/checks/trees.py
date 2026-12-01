"""Rooted binary trees as tuples, and an explicit one-marker backbone decomposition."""
from collections import Counter
from functools import cache
from itertools import combinations

MARK = -1


@cache
def leaves(tree):
    if isinstance(tree, int):
        return frozenset([tree])
    return leaves(tree[0]) | leaves(tree[1])


def comb(labels):
    labels = iter(sorted(labels))
    tree = next(labels)
    for leaf in labels:
        tree = (tree, leaf)
    return tree


def outgroup(tree, triple):
    """Return the singleton opposite the close pair on these three distinct leaves."""
    subset = frozenset(triple)
    while True:
        left, right = tree
        lhs = subset & leaves(left)
        if not lhs:
            tree = right
        elif len(lhs) == 3:
            tree = left
        elif len(lhs) == 1:
            return next(iter(lhs))
        else:
            return next(iter(subset - lhs))


def trees(labels):
    labels = frozenset(labels)
    if len(labels) == 1:
        yield next(iter(labels))
        return
    first = min(labels)
    rest = sorted(labels - {first})
    for size in range(len(rest)):
        for more in combinations(rest, size):
            lhs = {first, *more}
            for a in trees(lhs):
                for b in trees(labels-lhs):
                    yield a, b


def edges(tree):
    yield leaves(tree)
    if isinstance(tree, tuple):
        for child in tree:
            yield from edges(child)


def graft(tree, marker_value):
    if tree == MARK:
        return marker_value
    if isinstance(tree, int):
        return tree
    return tuple(graft(child, marker_value) for child in tree)


def expand(backbone, local):
    if isinstance(backbone, int):
        below = backbone
    else:
        below = tuple(expand(child, local) for child in backbone)
    return graft(local.get(leaves(backbone), MARK), below)


def projected_problem(backbone, placement, weighted):
    """Return a fixed loss and per-edge weighted triplets on its taxa plus MARK."""
    groups = {e: set() for e in edges(backbone)}
    for x,e in placement.items():
        groups[e].add(x)
    weights = {e: Counter() for e in groups}
    representative = expand(backbone, {e: comb(xs | {MARK}) for e,xs in groups.items()})
    fixed = 0
    for (triple, want), weight in weighted.items():
        scopes = Counter(placement[x] for x in triple if x in placement)
        owner = next((e for e,k in scopes.items() if k >= 2), None)
        if owner is None:
            fixed += weight * (outgroup(representative, triple) != want)
            continue
        others = set(triple) - groups[owner]
        if others:
            outside = next(iter(others))
            below = placement[outside] < owner if outside in placement else outside in owner
            if not below:
                fixed += weight * (outside != want)
                continue
        local_triple = tuple(sorted(set(triple) - others | ({MARK} if others else set())))
        local_want = MARK if want in others else want
        weights[owner][local_triple, local_want] += weight
    return fixed,weights


def loss(tree, weighted):
    return sum(w for (triple,want),w in weighted.items() if outgroup(tree,triple) != want)


def quartet(tree, four):
    """Return the lexicographically first side of the unrooted quartet split."""
    for pair in combinations(sorted(four),2):
        rest = tuple(sorted(set(four)-set(pair)))
        if all(outgroup(tree,(*pair,c)) == c for c in rest):
            return min(pair,rest)
    raise AssertionError('missing restricted cherry')
