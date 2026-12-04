"""Independent Fitch and split checks for the profile and exact trap."""

from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from rf_profile import (  # noqa: E402
    Column, canonical, copy_tree, cut, edge, edges, graft, nearest_improving_step,
    nontrivial_splits, placement_profile,
)


def fitch(tree, columns):
    left, right = edges(tree)[0]

    def combine(a, b):
        common = a[0] & b[0]
        return (common or (a[0] | b[0]), a[1] + b[1] + int(not common))

    def below(u, v, observed):
        if u < len(observed):
            return observed[u], 0
        a, b = (w for w in tree[u] if w != v)
        return combine(below(a, u, observed), below(b, u, observed))

    return sum(column.weight * combine(below(left, right, column.allowed),
                                       below(right, left, column.allowed))[1]
               for column in columns)


def brute_splits(tree, n):
    total = (1 << n) - 1
    splits = set()
    for u, v in edges(tree):
        todo = [(u, v)]
        mask = 0
        while todo:
            a, parent = todo.pop()
            if a < n:
                mask |= 1 << a
            todo.extend((b, a) for b in tree[a] if b != parent)
        if 2 <= mask.bit_count() <= n - 2:
            splits.add(canonical(mask, total))
    return splits


def add_leaf(tree, position, leaf, branch):
    u, v = position
    out = copy_tree(tree)
    out[u].remove(v)
    out[v].remove(u)
    out[u].add(branch)
    out[v].add(branch)
    out[branch] = {u, v, leaf}
    out[leaf] = {branch}
    return out


def all_trees(n):
    initial = {n: {0, 1, 2}, 0: {n}, 1: {n}, 2: {n}}

    def build(tree, leaf):
        if leaf == n:
            yield tree
        else:
            for position in edges(tree):
                yield from build(add_leaf(tree, position, leaf, n + leaf - 2), leaf + 1)

    yield from build(initial, 3)


def caterpillar(n):
    """Backbone on n-1 labels. Taxon n-1 is set aside for grafting."""
    m = n - 1
    tree = {n: {0, 1, 2}, 0: {n}, 1: {n}, 2: {n}}
    for label in range(3, m):
        current = edge(label - 1, next(iter(tree[label - 1])))
        tree = add_leaf(tree, current, label, n + label - 2)
    return tree


def binary_column(mask, n, weight):
    return Column(tuple(1 if (1 << j) & mask else 2 for j in range(n)), weight)


def trap_alignment(n):
    b = caterpillar(n)
    x = n - 1
    a, z = 0, n - 2
    start = add_leaf(b, edge(a, next(iter(b[a]))), x, 3 * n)
    target = add_leaf(b, edge(z, next(iter(b[z]))), x, 3 * n)
    full_y = (1 << x) - 1
    one_side = brute_splits(b, x) | {1 << i for i in range(x)}
    anchors = [binary_column(lift, n, 3)
               for mask in one_side for lift in (mask, mask | (1 << x))]
    endpoints = [binary_column((1 << a) | (1 << x), n, 1),
                 binary_column((1 << z) | (1 << x), n, 2)]
    assert all(0 < sum(1 for a in c.allowed if a == 1) < n for c in anchors)
    assert len(anchors) == 2 * len(edges(b))
    return start, target, anchors + endpoints, 3 * (3 * len(edges(b)) - 1)


def check_profile():
    rng = random.Random(871)
    total = 0
    trees = list(all_trees(7))
    for _ in range(5):
        tree, guide = rng.sample(trees, 2)
        cols = tuple(Column(tuple(rng.randint(1, 7) for _ in range(7)), rng.randrange(1, 4))
                     for _ in range(6))
        old, goal = brute_splits(tree, 7), brute_splits(guide, 7)
        assert old == nontrivial_splits(tree, 7)
        for a, b in edges(tree):
            for u, v in ((a, b), (b, a)):
                if len(tree[v]) == 1:
                    continue
                pruned = cut(tree, u, v)
                for p in placement_profile(pruned, cols, 3, 7, old, goal):
                    candidate = graft(pruned, p.edge)
                    direct = brute_splits(candidate, 7)
                    assert fitch(candidate, cols) == p.score
                    assert len(direct ^ old) == 2 * p.radius
                    assert len(direct ^ goal) == 2 * p.guide_distance
                    total += 1
    print(f"PASS: {total} direct Fitch, start RF and reference RF comparisons")


def check_trap():
    for n in range(5, 9):
        start, target, columns, base = trap_alignment(n)
        old, goal = brute_splits(start, n), brute_splits(target, n)
        assert not old & goal
        expected = {r: base + 6 for r in range(n - 2)}
        expected[0] = base + 5
        expected[n - 3] = base + 4
        minima = {}
        better = 0
        total = 0
        for tree in all_trees(n):
            splits = brute_splits(tree, n)
            radius = len(old - splits)
            score = fitch(tree, columns)
            minima[radius] = min(score, minima.get(radius, score))
            if score < base + 5:
                assert splits == goal
                better += 1
            total += 1
        assert minima == expected and better == 1
        best = nearest_improving_step(start, columns, 2)
        assert best is not None
        out, move = best
        assert move.radius == n - 3 and move.score == base + 4
        assert brute_splits(out, n) == goal
        assert nearest_improving_step(out, columns, 2) is None
        print(f"PASS: {n} taxa, all {total} trees and all RF shell minima")


def check_plateau():
    start, target, _, _ = trap_alignment(8)
    constant = (Column((1,) * 8),)
    assert nearest_improving_step(start, constant, 2) is None
    result = nearest_improving_step(start, constant, 2, guide_tree=start, diversify=True)
    assert result is not None
    moved, row = result
    assert row.score == 0 and row.guide_distance == 5
    assert not brute_splits(start, 8) & brute_splits(moved, 8)
    assert nearest_improving_step(target, constant, 2, guide_tree=start, diversify=True) is None
    print("PASS: distance-increasing parsimony plateau step")

if __name__ == "__main__":
    check_profile()
    check_trap()
    check_plateau()
