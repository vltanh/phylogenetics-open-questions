"""Minimum weight of a nominated Fitch state on an arbitrary rooted binary tree.

A leaf is its nonnegative weight. An ordered pair contains its child trees.
Coordinates of a profile correspond to upper bounds 1,...,r on root-set size.
"""
from __future__ import annotations


def join(left: tuple, right: tuple) -> tuple:
    states = len(left)
    if states != len(right) or states < 2:
        raise ValueError("both profiles must have the same size, at least two")
    out = []
    for i in range(1, states + 1):
        both = min(left[j - 1] + right[min(states, states + i - j) - 1]
                   for j in range(1, states + 1))
        out.append(min(both, left[i - 2], right[i - 2]) if i > 1 else both)
    return tuple(out)


def profile(tree, states: int) -> tuple:
    if states < 2:
        raise ValueError("use at least two states")
    if isinstance(tree, tuple):
        left, right = tree
        return join(profile(left, states), profile(right, states))
    if tree < 0:
        raise ValueError("leaf weights must be nonnegative")
    return (tree,) * states


def balanced(height: int):
    tree = 1
    for _ in range(height):
        tree = (tree, tree)
    return tree


def ternary_witness():
    def double(tree):
        return tree, tree

    a = (balanced(1), balanced(2))
    return double(double(a)), double((balanced(3), double(a)))


def literal(tree, states):
    if not isinstance(tree, tuple):
        return {1 << i: tree if i == 0 else 0 for i in range(states)}
    result = {}
    left_table, right_table = (literal(child, states) for child in tree)
    for left, x in left_table.items():
        for right, y in right_table.items():
            root = (left & right) or (left | right)
            if root not in result or result[root] > x + y:
                result[root] = x + y
    return result


def check():
    for t in (ternary_witness(), (0, (3, (1, (2, 5)))), ((2, 3), ((0, 7), 4))):
        for r in range(2, 7):
            table = literal(t, r)
            assert profile(t, r) == tuple(min(v for k, v in table.items()
                                             if k & 1 and k.bit_count() <= i)
                                          for i in range(1, r + 1))
    assert profile(ternary_witness(), 3) == (9, 6, 4)
    assert profile(balanced(6), 3) == (8, 6, 4)
    print("Weighted profiles and the 64-leaf comparison passed.")


if __name__ == "__main__":
    check()
