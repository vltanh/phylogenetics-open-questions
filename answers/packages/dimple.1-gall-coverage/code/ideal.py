"""Finite minimal-witness menus for a hereditary observation model."""

from itertools import combinations


def subsets(labels):
    labels = tuple(labels)
    for d in range(len(labels)+1):
        yield from map(frozenset, combinations(labels, d))


def witnesses(labels, left, right, record, bound=None):
    """Inclusion-minimal disagreement sets, with an optional proved size cap."""
    out = []
    for A in subsets(labels):
        if bound is not None and len(A) > bound:
            break
        if any(T <= A for T in out):
            continue
        if record(left, A) != record(right, A):
            out.append(A)
    return tuple(out)


def obstructions(labels, worlds, family, topology, aux, record, bound=None):
    """Yield each surviving pair and its menu of possible separating sets."""
    family = tuple(frozenset(Y) for Y in family)
    for a, b in combinations(worlds, 2):
        if aux(a) != aux(b) or topology(a) == topology(b):
            continue
        conflict = witnesses(labels, a, b, record, bound)
        if not any(T <= Y for T in conflict for Y in family):
            yield a, b, conflict


def feasible_prefixes(items, capacity, weight, labels):
    """Yield feasible label sets and permutations realizing them in a first bin."""
    items = tuple(items)
    if len(items) != len(set(items)) or any(not 0 < weight(i) <= capacity for i in items):
        raise ValueError("use distinct positive items already split to capacity")
    for B in subsets(items):
        if sum(weight(i) for i in B) <= capacity:
            yield frozenset().union(*(labels(i) for i in B)), tuple(
                sorted(items, key=lambda i: i not in B))
