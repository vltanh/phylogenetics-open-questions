"""Exact integer scores and rank-free ordering on nonplane tree shapes."""
from collections import defaultdict
from functools import cache
from math import comb


@cache
def shapes(n):
    if n == 1:
        return ((),)
    forest = []

    def extend(remaining, last, children):
        if not remaining:
            if len(children) >= 2:
                forest.append(tuple(sorted(children)))
            return
        for size in range(last, min(remaining, n - 1) + 1):
            for child in shapes(size):
                if children and size == last and child < children[-1]:
                    continue
                extend(remaining - size, size, children + [child])
    extend(n, 1, [])
    return tuple(forest)


@cache
def degree(tree):
    return max([len(tree), *(degree(t) for t in tree)])


@cache
def height(tree):
    return 0 if not tree else 1 + max(map(height, tree))


@cache
def rank(tree, k, compressed):
    if not tree:
        return 1
    children = sorted((rank(t, k, compressed) for t in tree), reverse=True)
    assert 2 <= len(children) <= k
    s = sum(comb(x + k - j - 1, k - j) for j, x in enumerate(children))
    return 1 - children[0] + s if compressed else s


@cache
def caterpillar(n):
    return () if n == 1 else tuple(sorted(((), caterpillar(n - 1))))


@cache
def balanced(n, k):
    if n == 1:
        return ()
    q, r = divmod(n, k)
    sizes = [q + 1] * r + [q] * (k - r)
    return tuple(sorted(balanced(size, k) for size in sizes if size))


def rank_forest(children):
    """Return relative CP rank identifiers for a forest in child-before-parent order.

    children[v] contains the integer handles of the children of vertex v.
    Identifiers compare across every vertex of the forest.
    """
    groups = defaultdict(list)
    heights = []
    for node, tips in enumerate(children):
        if len(tips) == 1 or any(c < 0 or c >= node for c in tips):
            raise ValueError("expected unary-free child-before-parent vertex handles")
        h = 0 if not tips else 1 + max(heights[c] for c in tips)
        heights.append(h)
        groups[h].append(node)
    ids = [0] * len(children)
    last_id = 0
    for h in sorted(groups):
        keys = [(tuple(sorted((ids[c] for c in children[v]), reverse=True)), v)
                for v in groups[h]]
        keys.sort()
        previous = None
        for word, vertex in keys:
            if word != previous:
                last_id += 1
                previous = word
            ids[vertex] = last_id
    return ids


def comparison_classes(trees):
    forest = []

    def visit(t):
        children = [visit(c) for c in t]
        forest.append(children)
        return len(forest) - 1

    roots = [visit(t) for t in trees]
    ids = rank_forest(forest)
    return [t for _, t in sorted(zip((ids[r] for r in roots), trees))]


def check():
    # Compare all height classes across all eligible sizes, including cross-size ties.
    for k, size_limit in [(2, 12), (3, 10), (4, 9), (5, 7), (6, 7), (7, 6)]:
        trees = []
        for n in range(1, size_limit + 1):
            fixed = [t for t in shapes(n) if degree(t) <= k]
            assert len(set(fixed)) == len(fixed)
            for compressed in (False, True):
                ordered = sorted(fixed, key=lambda t: rank(t, k, compressed))
                assert ordered[0] == balanced(n, k) and ordered[-1] == caterpillar(n)
                if n <= k:
                    assert rank(ordered[0], k, compressed) == n
            trees.extend(fixed)
        expected = comparison_classes(trees)
        for compressed in (False, True):
            order = sorted(trees, key=lambda t: rank(t, k, compressed))
            assert order == expected
            assert len({rank(t, k, compressed) for t in trees}) == len(trees)
        print(f"k={k}, n<={size_limit}, {len(trees)} distinct shapes in common order")


if __name__ == "__main__":
    check()
