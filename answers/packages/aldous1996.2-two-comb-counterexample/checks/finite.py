"""Check the signed direction by labelling its leaves and intersecting the clades."""

from collections import Counter
from itertools import permutations
from math import factorial


def comb(n):
    return None if n == 1 else (None, comb(n-1))


def L(t):
    return (None, t)


def M(t):
    return (comb(2), t)


def N(t):
    return (comb(3), t)


B = M(comb(2))
direction = [
    (2, L(L(L(L(B))))), (-4, L(M(L(B)))), (-2, L(M(M(comb(3))))),
    (4, L(N(B))), (-4, M(comb(6))), (2, M(L(M(comb(3))))), (10, M(M(comb(4)))),
    (-1, M(M(B))), (-8, M(N(comb(3)))), (4, N(M(comb(3)))),
    (-2, (comb(4), B)), (-1, (B, B)),
]


def label(tree, leaves):
    """Use bit masks for descendant sets. Include the root last."""
    if tree is None:
        return [next(leaves)]
    left, right = (label(t, leaves) for t in tree)
    return left + right + [left[-1] | right[-1]]


def main():
    assert sum(a for a, _ in direction) == 0
    leaves = [1 << i for i in range(8)]
    joints = {k: Counter() for k in (1, 2, 3, 4)}
    for a, tree in direction:
        for order in permutations(leaves):
            clusters = label(tree, iter(order))
            assert clusters[-1] == 255 and len(set(clusters)) == 15
            for k, joint in joints.items():
                group = (1 << k) - 1
                if group in clusters:
                    joint[frozenset(z & ~group for z in clusters if z & ~group)] += a
    for k in (1, 2, 3):
        assert all(v == 0 for v in joints[k].values())
    expected = Counter()
    for order in permutations(leaves[4:]):
        expected[frozenset(label(B, iter(order)))] += factorial(4)
    assert joints[4] == expected
    print("The signed direction preserves smaller samples and cherry deletion.")
    print("Prescribed quartet deletion leaves exactly the uniform balanced shape contribution.")


if __name__ == "__main__":
    main()
