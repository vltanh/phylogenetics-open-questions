"""Reconstruction on promised inputs. Labels are distinct, hashable and sortable."""

from collections import defaultdict
from itertools import combinations, permutations


def clusters(tree, labels):
    """Include the known full cluster in a same-tree report."""
    return frozenset(tree) | {frozenset(labels)}


def nested(labels, tree):
    """Keep containment pairs from a single record, including repetitions."""
    row = clusters(tree, labels)
    return frozenset((parent, child) for parent in row for child in row if child <= parent)


def decode(labels, pairs):
    """Return vertices and arcs of the inclusion diagram reached from the full set."""
    root = frozenset(labels)
    by_parent = defaultdict(set)
    for parent, child in pairs:
        if child and child < parent <= root:
            by_parent[parent].add(child)
    pending = [root]
    seen = {root}
    edges = set()
    while pending:
        parent = pending.pop()
        options = by_parent[parent]
        for child in options:
            if any(child < other for other in options):
                continue
            edges.add((parent, child))
            if child not in seen:
                pending.append(child)
                seen.add(child)
    return frozenset(seen), frozenset(edges)


def binary_lift(labels, diagram):
    """Lift a diagram with indegrees at most two to its tree-child topology."""
    vertices, edges = diagram
    parents = defaultdict(set)
    for u, v in edges:
        parents[v].add(u)
    if any(len(group) > 2 for group in parents.values()):
        raise ValueError("a stack is required")
    if any(frozenset([x]) not in vertices for x in labels):
        raise ValueError("a leaf is missing")
    split = {v for v in vertices if len(parents[v]) == 2}
    lifted = {(u, ("h", v) if v in split else v) for u, v in edges}
    lifted.update((("h", v), v) for v in split)
    return lifted, {x: frozenset([x]) for x in labels}


def patterns(labels, tree):
    for size in (3, 4):
        for group in combinations(labels, size):
            subset = frozenset(group)
            yield subset, frozenset(c & subset for c in tree if c & subset and subset - c)


def triple(tree, x, y, z):
    return any(x in c and y in c and z not in c for c in tree)


def expand(arcs, tips, x, partners):
    """Add one bottom event, using the current tip vertices as branching vertices."""
    parent = []
    for label in partners:
        p = tips[label]
        parent.append(p)
        tips[label] = ("side", x, label)
        arcs.add((p, tips[label]))
    tips[x] = ("leaf", x)
    if len(parent) == 1:
        arcs.add((parent[0], tips[x]))
    else:
        h = ("h", x)
        arcs.update((p, h) for p in parent)
        arcs.add((h, tips[x]))


def recover(labels, support):
    """Reconstruct a temporal tree-child network from small restriction sets."""
    active = set(labels)
    forms = defaultdict(set)
    for group, tree in support:
        forms[group].add(tree)

    def seen(x, y, z):
        return any(triple(tree, x, y, z) for tree in forms[frozenset([x, y, z])])

    def cherry(x, y):
        for z in active - {x, y}:
            trees = forms[frozenset([x, y, z])]
            if not trees or not all(triple(t, x, y, z) for t in trees):
                return False
        return True

    def fan(x, a, b):
        trees = forms[frozenset([x, a, b])]
        if not (seen(x, a, b) and seen(x, b, a)) or seen(a, b, x):
            return False
        if not all(triple(t, x, a, b) or triple(t, x, b, a) for t in trees):
            return False
        for y in active - {x, a, b}:
            larger = forms[frozenset([x, a, b, y])]
            if not larger:
                return False
            for t in larger:
                if not ((triple(t, x, a, b) and triple(t, x, a, y)) or
                        (triple(t, x, b, a) and triple(t, x, b, y))):
                    return False
            if seen(a, y, b) and not seen(x, y, b):
                return False
            if seen(b, y, a) and not seen(x, y, a):
                return False
        return True

    steps = []
    while len(active) > 1:
        event = next(((x, (a,)) for x, a in combinations(sorted(active), 2)
                      if cherry(x, a)), None)
        if event is None:
            event = next(((x, (a, b)) for x, a, b in permutations(sorted(active), 3)
                          if a < b and fan(x, a, b)), None)
        if event is None:
            raise ValueError("no bottom event")
        steps.append(event)
        active.remove(event[0])
    arcs = set()
    tips = {active.pop(): ("root",)}
    for x, partners in reversed(steps):
        expand(arcs, tips, x, partners)
    return arcs, tips
