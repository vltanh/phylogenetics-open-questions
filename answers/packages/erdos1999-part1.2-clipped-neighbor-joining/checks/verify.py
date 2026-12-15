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


def check_influence():
    """Check the product shifts using all short counts and threshold scores."""
    def multiply(p, q):
        out = [Fraction(0)] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                out[i+j] += a*b
        return out

    for rho in (Fraction(1, 7), Fraction(1, 2)):
        p = (1+rho)/2
        for length in range(1, 22):
            masses = []
            for k in range(length+1):
                law = [Fraction(1)]
                for i in range(length):
                    law = multiply(law, [1-p, p] if i < k else [p, 1-p])
                assert sum(law) == 1
                masses.append(law)
            for k, (left, right) in enumerate(zip(masses, masses[1:])):
                diff = [u-v for u, v in zip(left, right)]
                assert sum(diff) == 0
                change = Fraction(0)
                for d in reversed(diff):
                    change += d
                    assert 0 <= -change
                    assert length*change**2 <= 16*rho**2
                assert left == masses[length-k][::-1]


def check_reveal():
    for radius in range(1, 16):
        for depth in range(radius, 2*radius+7):
            for previous in range(radius, depth+1):
                for shared in range(previous):
                    if depth+previous-2*shared > 2*radius:
                        assert shared <= depth-radius
    # A shallower terminal segment can intersect a deeper upstream prefix.
    radius, shallow, deep, shared = 3, 4, 10, 3
    assert shallow + deep - 2*shared > 2*radius
    assert shallow-radius < shared <= deep-radius


def check_scores():
    for n in range(6, 80):
        largest_row_cost = Fraction(2*n, 8*(n-2))
        assert Fraction(6) - Fraction(1, 4) - (5+Fraction(1, 4)) > largest_row_cost


if __name__ == "__main__":
    check_binary_truncation()
    check_fringe()
    check_terminal_coupling()
    check_influence()
    check_reveal()
    check_scores()
    print("Moment, fringe, coupling, influence, exposure and score checks passed.")
