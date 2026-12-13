"""Exact arithmetic checks for the random-tree and reset calculations."""

from fractions import Fraction
from functools import cache
from itertools import permutations, product
from math import comb


def check_binary_truncation():
    for radius in range(1, 101):
        t = Fraction(1, 100 * (radius + 1) ** 2)
        # Use exp(t) <= 1 / (1 - t). The induction envelope then
        # gives an exact rational certificate for the mgf recurrence.
        for step in range(1, radius + 1):
            u = 3 * t * step
            assert u <= Fraction(1, 4) and u * u <= t
            assert (1 + u + u * u / 2) / (1 - t) - 1 <= u + 2 * t + u * u
            assert u + 2 * t + u * u <= 3 * t * (step + 1)


@cache
def plane_trees(leaves):
    if leaves == 1:
        return (None,)
    return tuple((left, right)
                 for split in range(1, leaves)
                 for left in plane_trees(split)
                 for right in plane_trees(leaves - split))


def preorder(tree):
    if tree is None:
        return (0,)
    return (2,) + preorder(tree[0]) + preorder(tree[1])


def check_fringe():
    target = (2, 0, 2, 0, 2, 0, 0)

    def descendants(tree):
        if tree is None:
            return [tree]
        return [tree] + descendants(tree[0]) + descendants(tree[1])

    for leaves in range(2, 10):
        population = plane_trees(leaves)
        assert len(population) == comb(2 * leaves - 2, leaves - 1) // leaves
        for tree in population:
            word = preorder(tree)
            exact = any(preorder(node) == target for node in descendants(tree))
            assert exact == any(word[i:i + 7] == target for i in range(len(word)))

    motifs = 0
    for ranks in permutations(range(5)):
        if min(ranks[0], ranks[4]) > max(ranks[1:4]) and ranks[2] != max(ranks[1:4]):
            motifs += 1
    assert Fraction(motifs, 120) == Fraction(1, 15)


def check_terminal_coupling():
    probability = [Fraction(2, 3), Fraction(1, 2), Fraction(1, 3)]
    for root in (0, 1):
        joint = [Fraction(0), Fraction(0)]
        for resets in product(range(2), repeat=3):
            event = Fraction(1)
            for i, reset in enumerate(resets):
                event *= (1 - probability[i]) if reset else probability[i]
            if any(resets):
                joint[0] += event / 2
                joint[1] += event / 2
            else:
                joint[root] += event
        copy = probability[0] * probability[1] * probability[2]
        assert joint[root] == (1 + copy) / 2
        assert joint[1 - root] == (1 - copy) / 2


if __name__ == "__main__":
    check_binary_truncation()
    check_fringe()
    check_terminal_coupling()
    print("Checked 5,050 mgf induction steps, the Catalan fringe pattern, 120 gap ranks,"
          " and exact reset-channel cases.")
