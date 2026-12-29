"""Compare the topology criterion to exhaustive rooted-tree feasibility checks."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from refine import refine, Infeasible
from random import Random


@lru_cache
def binary_trees(labels):
    """Every rooted binary tree with these leaves, in canonical child order."""
    if len(labels) == 1:
        return (labels[0],)
    result = []
    for size in range(len(labels) - 1):
        for left in combinations(labels[1:], size):
            left = (labels[0], *left)
            right = tuple(x for x in labels if x not in left)
            for a in binary_trees(left):
                for b in binary_trees(right):
                    result.append((a, b))
    return tuple(result)


def topology_paths(tree, route=()):
    if isinstance(tree, int):
        return {tree: route}
    return topology_paths(tree[0], (*route, 0)) | topology_paths(tree[1], (*route, 1))


def ancestor(a, b):
    size = 0
    for i, j in zip(a, b):
        if i != j:
            break
        size += 1
    return a[:size]


def is_ancestor(a, b):
    return len(a) < len(b) and b[:len(a)] == a


def feasible(tree, leaf_depth, known):
    paths = topology_paths(tree)
    fixed = {paths[i]: x for i, x in leaf_depth.items()}
    for (i, j), height in known.items():
        v = ancestor(paths[i], paths[j])
        if v in fixed and fixed[v] != height:
            return False
        fixed[v] = height
    return all(x > 0 for x in fixed.values()) and all(
        x < y for a, x in fixed.items() for b, y in fixed.items() if is_ancestor(a, b)
    )


def topology(node, tips, known):
    """Directly verify lengths, leaf names and observed least common ancestors."""
    def walk(t, lower):
        assert lower < t.depth
        if not t.children:
            assert t.depth == tips[t.label]
            return {t.label}, t.label
        a, b = (walk(c, t.depth) for c in t.children)
        if min(a[0]) > min(b[0]):
            a, b = b, a
        assert a[0].isdisjoint(b[0])
        for i in a[0]:
            for j in b[0]:
                assert known.get((i, j), t.depth) == known.get((j, i), t.depth) == t.depth
        return a[0] | b[0], (a[1], b[1])

    labels, shape = walk(node, 0)
    assert labels == tips.keys()
    return shape


def candidates(labels, leaf_depth, known):
    assert set(labels) == leaf_depth.keys()
    try:
        pair = refine(leaf_depth, known)
    except Infeasible:
        return []
    return [topology(t, leaf_depth, known) for t in pair if t is not None]


def validate(labels, leaf_depth, known):
    actual = {tree for tree in binary_trees(labels) if feasible(tree, leaf_depth, known)}
    found = candidates(labels, leaf_depth, known)
    assert set(found) <= actual
    assert len(set(found)) == len(found) == min(2, len(actual))


assert candidates((0, 1, 2), {0: 3, 1: 3, 2: 1}, {(0, 1): 2}) == [((0, 1), 2)]
assert len(candidates((0, 1, 2), {0: 3, 1: 3, 2: 3}, {(0, 1): 2})) == 2


def data(tree, rng, uneven):
    paths = topology_paths(tree)
    nodes = {p[:k] for p in paths.values() for k in range(len(p) + 1)}
    levels = {(): Fraction(1, 2)}
    for p in sorted(nodes - {()}, key=lambda p: (len(p), p)):
        levels[p] = levels[p[:-1]] + Fraction(rng.randrange(1, 5), 2)
    leaves = {
        x: levels[p] if uneven else max(levels.values()) + 1
        for x, p in paths.items()
    }
    known = {p: levels[ancestor(paths[p[0]], paths[p[1]])] for p in combinations(sorted(paths), 2)}
    return leaves, known


rng = Random(1739)
for n in (3, 4, 5, 6):
    labels = tuple(range(n))
    trees = binary_trees(labels)
    chosen = trees if n <= 4 else rng.sample(trees, 6)
    for truth in chosen:
        for uneven in (False, True):
            leaves, heights = data(truth, rng, uneven)
            m = len(heights)
            masks = range(1 << m) if n <= 4 else rng.sample(range(1 << m), 8)
            for mask in masks:
                visible = {pair: h for i, (pair, h) in enumerate(heights.items()) if mask >> i & 1}
                validate(labels, leaves, visible)
# Include contradictory level assignments without a realizability promise.
labels = tuple(range(4))
for tips in ([4, 4, 4, 4], [1, 3, 4, 4]):
    for levels in product((None, 1, 2, 3), repeat=6):
        known = {p: v for p, v in zip(combinations(labels, 2), levels) if v is not None}
        validate(labels, dict(enumerate(tips)), known)
print("Sparse witnesses and rejection agree with exhaustive topology feasibility.")
