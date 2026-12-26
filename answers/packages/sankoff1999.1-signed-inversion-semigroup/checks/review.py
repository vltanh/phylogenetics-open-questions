"""Check finite signed-reversal laws on synthetic circular words."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations, product

import semigroup as subject


def eriksen_example():
    # Example 4 of Eriksen (2002), in successive positive/negative position order.
    scaled = (
        (3, 1, 0, 1, 0, 1),
        (1, 3, 1, 0, 1, 0),
        (0, 1, 2, 2, 0, 1),
        (1, 0, 2, 2, 1, 0),
        (0, 1, 0, 1, 3, 1),
        (1, 0, 1, 0, 1, 3),
    )
    positions = (1, -1, 2, -2, 3, -3)
    tested = subject.tagged_kernel(3, 1)
    for i, position in enumerate(positions):
        actual = defaultdict(F)
        for child, weight in tested.rows[tested.index[(position,)]]:
            actual[tested.states[child][0]] += weight
        assert tuple(actual[j] for j in positions) == tuple(F(w, 6) for w in scaled[i])
    law = (F(1), F(0), F(0), F(0), F(0), F(0))
    eigenpairs = ((6, F(1, 6)), (3, F(7, 12)), (2, F(1, 6)), (-1, F(1, 12)))
    for count in range(16):
        assert law[0] == sum(weight * F(value, 6)**count for value, weight in eigenpairs)
        law = tuple(sum(law[i] * F(scaled[i][j], 6) for i in range(6)) for j in range(6))


def one_event_tree_law():
    labels = tuple(range(1, 4))
    words = tuple(
        tuple(sign * label for sign, label in zip(signs, ordering, strict=True))
        for ordering in permutations(labels)
        for signs in product((-1, 1), repeat=len(labels))
    )
    cuts = tuple((l, r) for l in range(4) for r in range(l+1, 4))
    internal_sides = ((0, 1), (0, 2), (0, 3))
    changed_leaves = ((0,), (1,), (2,), (3,), *internal_sides)
    for descendants in changed_leaves:
        actual = defaultdict(F)
        for root in words:
            for i, j in cuts:
                changed = root[0] if i else -root[j-1]
                pattern = tuple(changed if leaf in descendants else root[0] for leaf in range(4))
                actual[pattern] += F(1, len(words) * len(cuts))
        approximate = defaultdict(F)
        kernel = subject.surrogate_kernel(len(labels))
        for i, root in enumerate(kernel.states):
            for j, p in kernel.rows[i]:
                changed = kernel.states[j]
                pattern = tuple(changed if leaf in descendants else root for leaf in range(4))
                approximate[pattern] += p / len(kernel.states)
        assert actual == approximate


if __name__ == "__main__":
    eriksen_example()
    one_event_tree_law()
    print("Published four-gene spectrum and exact one-event tree laws passed")
