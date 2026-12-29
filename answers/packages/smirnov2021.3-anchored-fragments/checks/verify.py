"""Compare the topology criterion to exhaustive rooted-tree feasibility checks."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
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


def components(labels, edges):
    nearby = {i: set() for i in labels}
    for i, j in edges:
        nearby[i].add(j)
        nearby[j].add(i)
    result = []
    seen = set()
    for start in labels:
        if start in seen:
            continue
        component = [start]
        seen.add(start)
        for i in component:
            new_neighbors = sorted(nearby[i] - seen)
            seen.update(new_neighbors)
            component.extend(new_neighbors)
        result.append(frozenset(component))
    return result


def root_splits(labels, leaf_depth, known):
    """The at most two witnesses needed by the uniqueness test."""
    groups = components(labels, known)
    all_leaves = frozenset(labels)
    if len(groups) > 1:
        yield groups[0], all_leaves - groups[0]
        if len(groups) > 2:
            yield groups[0] | groups[1], all_leaves - groups[0] - groups[1]
            return
    if not known:
        return
    height = min(known.values())
    if height >= min(leaf_depth.values()):
        return
    blocks = components(labels, (p for p, v in known.items() if v > height))
    bindex = {x: j for j, block in enumerate(blocks) for x in block}
    nearby = {i: set() for i in range(len(blocks))}
    for (a, b), v in known.items():
        if v != height:
            continue
        i, j = bindex[a], bindex[b]
        assert i != j
        nearby[i].add(j)
        nearby[j].add(i)
    color = {}
    for start in nearby:
        if start in color:
            continue
        queue = [start]
        color[start] = 0
        for i in queue:
            for j in nearby[i]:
                if j in color:
                    assert color[i] != color[j]
                else:
                    color[j] = 1 - color[i]
                    queue.append(j)
    left = frozenset(x for x in labels if color[bindex[x]] == 0)
    assert left and left != all_leaves
    yield left, all_leaves - left


def candidates(labels, leaf_depth, known):
    """Return a unique topology or two feasible and different witnesses."""
    if len(labels) == 1:
        return [labels[0]]
    result = []
    for left, right in root_splits(labels, leaf_depth, known):
        if min(right) < min(left):
            left, right = right, left
        left_choices = candidates(tuple(sorted(left)),
                                  {i: leaf_depth[i] for i in left},
                                  {p: v for p, v in known.items() if set(p) <= left})
        right_choices = candidates(tuple(sorted(right)),
                                   {i: leaf_depth[i] for i in right},
                                   {p: v for p, v in known.items() if set(p) <= right})
        for a in left_choices:
            for b in right_choices:
                result.append((a, b))
                if len(result) == 2:
                    return result
    return result


def validate(labels, leaf_depth, known):
    actual = {tree for tree in binary_trees(labels) if feasible(tree, leaf_depth, known)}
    found = candidates(labels, leaf_depth, known)
    assert 1 <= len(found) <= 2 and set(found) <= actual
    assert (len(found) == 1) == (len(actual) == 1)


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
instances = 0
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
                instances += 1
print(f"Verified {instances} masks by exhaustive topology feasibility, plus two anchor-depth examples.")
