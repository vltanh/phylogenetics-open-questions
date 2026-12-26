"""Rooted and unrooted binary-input MCS reductions on abstract leaf labels."""

from dataclasses import dataclass


def caterpillar(children):
    """Join the specified leaves or subtrees along a rooted binary spine."""
    spine = children[-1]
    for subtree in reversed(children[:-1]):
        spine = (subtree, spine)
    return spine


@dataclass(frozen=True)
class Instance:
    binary: tuple
    second: tuple
    labels: frozenset
    threshold: int
    baseline: tuple
    payload: tuple


def reduction(universe, sets):
    universe = frozenset(universe)
    sets = tuple(tuple(items) for items in sets)
    if not universe or len(universe) % 3 or not sets:
        raise ValueError("use a nonempty universe of size 3q and at least one set")
    if any(len(set(items)) != 3 or not set(items) <= universe for items in sets):
        raise ValueError("each set must contain three distinct universe elements")
    q = len(universe) // 3
    p = q + 2
    b = 2 * p + 2
    baseline = tuple(tuple(f"d:{i}:{j}" for j in range(b)) for i in range(len(sets)))
    payload = tuple({u: tuple(f"p:{i}:{j}:{k}" for k in range(p)) for j, u in enumerate(items)}
                    for i, items in enumerate(sets))
    gadgets = []
    for private, occurrence in zip(baseline, payload):
        payload_subtrees = tuple(caterpillar(block) for block in occurrence.values())
        payload_root = caterpillar(payload_subtrees)
        gadgets.append(caterpillar(private + (payload_root,)))
    element_children = {}
    for occurrence in payload:
        for u, block in occurrence.items():
            element_children.setdefault(u, []).extend(block)
    second = tuple(map(caterpillar, baseline)) + tuple(map(caterpillar, element_children.values()))
    labels = frozenset(label for private in baseline for label in private) | frozenset(
        label for occurrence in payload for block in occurrence.values() for label in block)
    return Instance(caterpillar(gadgets), second, labels,
                    len(sets) * b + q * (p - 2), baseline, payload)


def anchor(instance):
    """Use a split representation with the original and anchor roots joined."""
    labels = tuple(f"anchor:{i}" for i in range(len(instance.labels) + 1))
    branch = caterpillar(labels)
    return (instance.binary, branch), (instance.second, branch), frozenset(labels)


def restrict(tree, keep):
    """Suppress unary vertices while projecting a rooted tree onto the leaves."""
    if isinstance(tree, str):
        return tree if tree in keep else None
    children = tuple(x for child in tree if (x := restrict(child, keep)) is not None)
    if len(children) == 1:
        return children[0]
    return children or None


def clades(tree):
    """Return all nonempty clusters, including singletons and the root cluster."""
    if tree is None:
        return frozenset(), []
    if isinstance(tree, str):
        leaves = frozenset([tree])
        return leaves, [leaves]
    children = [clades(child) for child in tree]
    leaves = frozenset.union(*(leaf_set for leaf_set, _ in children))
    return leaves, [leaves] + [cluster for _, clusters in children for cluster in clusters]


def compatible(left, right, keep, *, unrooted=False):
    _, lhs = clades(restrict(left, keep))
    _, rhs = clades(restrict(right, keep))
    if unrooted:
        return all(not (a & b and a - b and b - a and keep - (a | b))
                   for a in lhs for b in rhs)
    return all(not (a & b) or a <= b or b <= a for a in lhs for b in rhs)


def cover_witness(instance, chosen):
    """Keep the payload for chosen cover indices and each other baseline."""
    keep = set()
    for i, (private, occurrence) in enumerate(zip(instance.baseline, instance.payload)):
        if i in chosen:
            for block in occurrence.values():
                keep.update(block)
        else:
            keep.update(private)
    return frozenset(keep)
