"""Construct the recursive examples and every deletion witness using edge splits."""
from dataclasses import dataclass
from functools import cache
from itertools import combinations


def leaf_set(order):
    return sum(1 << x for x in order)


def tree_sides(order):
    """Both orientations, including every pendant cut."""
    full = leaf_set(order)
    parts = {1 << x for x in order}
    parts.update(leaf_set(order[:i]) for i in range(1, len(order)))
    return frozenset(parts | {full ^ part for part in parts})


def displayed(sides, q):
    a, b, c, d = (1 << x for x in q)
    return any(s & a and s & b and not s & (c | d) for s in sides)


def check_tree(order, sides):
    full = leaf_set(order)
    assert len(sides) == 2 * (2 * len(order) - 3)
    assert all((full ^ side) in sides for side in sides)
    assert all((1 << x) in sides for x in order)
    for s, t in combinations(sides, 2):
        assert not (s & t and s & ~t and t & ~s and full & ~(s | t))


def assemble(A, B, ta, tb, i, j, bridge=False):
    a, b = leaf_set(A), leaf_set(B)
    al, bl = leaf_set(A[:i]), leaf_set(B[:j])
    assert al in ta and bl in tb
    components = [(al, ta), (a ^ al, ta), (bl, tb), (b ^ bl, tb)]
    parts = {s for component, tree in components for s in tree if s & component == s}
    parts.add(a if bridge else al | bl)
    return frozenset(parts | {(a | b) ^ s for s in parts})


@dataclass
class Example:
    order: tuple
    tree: frozenset
    private: dict


@cache
def construct(labels):
    n = len(labels)
    if n < 6:
        target = tree_sides(labels)
        witnesses = {}
        for i in range(n-3):
            a, b, c, d = labels[i:i+4]
            perm = list(labels)
            perm[i+1], perm[i+2] = c, b
            witnesses[a, b, c, d] = tree_sides(perm)
        return Example(labels, target, witnesses)
    left, right = construct(labels[:n//2]), construct(labels[n//2:])
    A, B = left.order, right.order
    p = len(A)-1
    terminal = A[0], B[0], A[-1], B[-1]
    target = assemble(A, B, left.tree, right.tree, p, 1)
    order = A[:-1] + (B[0], A[-1]) + B[1:]
    assert target == tree_sides(order)
    witnesses = {terminal: assemble(A, B, left.tree, right.tree, p, 1, True)}
    for i in range(1, len(A)):
        for j in range(1, len(B)):
            if (i, j) != (p, 1):
                witnesses[A[i-1], A[i], B[j-1], B[j]] = assemble(A, B, left.tree, right.tree, i, j)
    for q, rival in left.private.items():
        witnesses[q] = assemble(A, B, rival, right.tree, p, 1)
    for q, rival in right.private.items():
        witnesses[q] = assemble(A, B, left.tree, rival, p, 1)
    assert len(witnesses) == p*(len(B)-1) + len(left.private) + len(right.private)
    return Example(order, target, witnesses)


def check(n):
    e = construct(tuple(range(n)))
    check_tree(e.order, e.tree)
    assert all(displayed(e.tree, q) for q in e.private)
    for q, rival in e.private.items():
        check_tree(e.order, rival)
        assert {r for r in e.private if not displayed(rival, r)} == {q}
    return len(e.private)


if __name__ == '__main__':
    for n in range(3, 25):
        print(n, check(n), flush=True)
