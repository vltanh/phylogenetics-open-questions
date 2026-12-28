"""Independent compatibility oracle by collapsing literal cherries."""

from collections import defaultdict
from functools import cache

from verify import count_series, shapes


def join(a, b):
    return tuple(sorted((a, b), key=repr))


def unit_shape(t):
    if not t:
        return 1
    return join(*(unit_shape(child) for child in t))


def skeleton(t):
    if isinstance(t, int):
        return 1
    return join(*(skeleton(child) for child in t))


def counts(t):
    if isinstance(t, int):
        yield t
    else:
        for child in t:
            yield from counts(child)


def collapse_once(tree):
    if isinstance(tree, int):
        return
    a, b = tree
    if isinstance(a, int) and isinstance(b, int):
        yield a + b
    for smaller in collapse_once(a):
        yield join(smaller, b)
    for smaller in collapse_once(b):
        yield join(a, smaller)


@cache
def all_collapses(tree):
    return {tree}.union(*(all_collapses(smaller) for smaller in collapse_once(tree)))


def leaf_count(t):
    return sum(counts(t))


def depth(t):
    return 0 if isinstance(t, int) else 1 + max(map(depth, t))


def plant(tree, replacement):
    if isinstance(tree, int):
        return replacement
    a, b = tree
    if depth(a) < depth(b):
        a, b = b, a
    return join(plant(a, replacement), b)


def recover(tree, size):
    if leaf_count(tree) == size:
        return 1, tree
    if isinstance(tree, int):
        return None
    a, b = tree
    if depth(a) == depth(b):
        return None
    if depth(a) < depth(b):
        a, b = b, a
    result = recover(a, size)
    return (join(result[0], b), result[1]) if result is not None else None


def compatibility_oracle():
    w = count_series(12)
    for n in range(1, 12):
        compatible = defaultdict(set)
        for tree in map(unit_shape, shapes(n)):
            for coarse in all_collapses(tree):
                compatible[coarse].add(tree)
        by_skeleton = defaultdict(list)
        for weighted, witnesses in compatible.items():
            weights = tuple(counts(weighted))
            assert sum(weights) == n
            k = len(weights)
            distinct = len(witnesses)
            heavy = tuple(a for a in weights if a > 1)
            tied = len(heavy) <= 1 or heavy == (2, 2)
            assert distinct <= w[n-k+1]
            assert (distinct == w[n-k+1]) == tied
            by_skeleton[skeleton(weighted)].append(distinct)
            if k == 2:
                a, b = weights
                expected = w[a] * w[b] if a != b else w[a] * (w[a] + 1) // 2
                assert distinct == expected
        for unweighted, candidates in by_skeleton.items():
            assert max(candidates) == w[n-leaf_count(unweighted)+1]


def height_recovery():
    for a in range(1, 10):
        for b in range(2, 10):
            for tree in map(unit_shape, shapes(a)):
                for insertion in map(unit_shape, shapes(b)):
                    assert recover(plant(tree, insertion), b) == (tree, insertion)


if __name__ == '__main__':
    compatibility_oracle()
    height_recovery()
    print('Cherry-collapse compatibility, skeleton extrema and tallest-branch recovery checks passed.')
