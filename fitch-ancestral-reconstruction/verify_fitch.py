"""Exact checks for the Fitch versus coin-toss accuracy bounds. Python 3.10+."""

from fractions import Fraction as F
from itertools import product


def transition_weights(r, retention):
    """Integer numerators for K(i,i) and K(i,j), and a common denominator."""
    a, b = retention.as_integer_ratio()
    return b + (r - 1) * a, b - a, r * b


def three_leaf_accuracies(r, x, y, z, v=None):
    """Sum over all hidden and leaf assignments given root state 0."""
    if v is None:
        v = z
    edges = [transition_weights(r, t) for t in (x, y, z, v)]

    def weight(edge, parent, child):
        same, different, _ = edges[edge]
        return same if parent == child else different

    fitch_units = coin_units = weight_sum = 0
    for stem_state, left, leaf_b, leaf_c in product(range(r), repeat=4):
        w = (weight(0, 0, left) * weight(1, 0, stem_state)
             * weight(2, stem_state, leaf_b) * weight(3, stem_state, leaf_c))
        left_set = {left}
        cherry_set = {leaf_b, leaf_c}
        root_set = (left_set & cherry_set) or (left_set | cherry_set)
        if 0 in root_set:
            fitch_units += w * (6 // len(root_set))
        coin_units += w * (2 * (left == 0) + (leaf_b == 0) + (leaf_c == 0))
        weight_sum += w
    denominator = edges[0][2] * edges[1][2] * edges[2][2] * edges[3][2]
    assert weight_sum == denominator
    return F(fitch_units, 6 * denominator), F(coin_units, 4 * denominator)


def formula_gap(r, x, y, u, v=None):
    if v is None:
        v = u
    return F(r-1, 12*r*r) * (
        2*x*(1-u*v)*(5-r) + y*(u+v-2*u*v)*(r-2)*(1+4*x)
    )


def merge_checks():
    """Check every pair of extremal set laws in the positive theorem."""
    count = 0
    for r in range(2, 6):
        laws = []
        for size in range(1, r+1):
            masks = [a for a in range(1, 1 << r) if a.bit_count() == size]
            laws.extend([masks, [a for a in masks if a & 1]])

        def accuracy(masks):
            return sum((F(a & 1, a.bit_count()) for a in masks), F(0)) / len(masks)

        for left, right in product(laws, repeat=2):
            combined = [(a & b) or (a | b) for a, b in product(left, right)]
            assert accuracy(combined) >= (accuracy(left) + accuracy(right)) / 2
            count += 1
    print(f"{count} pairs of extremal set laws verified")


if __name__ == "__main__":
    merge_checks()
    arbitrary = (F(3, 4), F(1, 4), F(1, 5))
    clock = (F(1, 64), F(1, 56), F(7, 8))
    jin = (F(1, 20), F(1, 16), F(4, 5))
    for params, sizes in [(arbitrary, range(2, 11)), (clock, range(2, 11)),
                          (jin, [20])]:
        x, y, z = params
        for r in sizes:
            mp, coin = three_leaf_accuracies(r, x, y, z)
            assert mp - coin == formula_gap(r, x, y, z)
            assert coin == (1 + (r - 1) * (x + y*z) / 2) / r
            if params == arbitrary:
                assert (mp < coin) == (r >= 6)
                if r == 6:
                    assert (mp, coin) == (F(269, 540), F(1, 2))
                    print(f"Six states on the nonclock tree: Fitch {mp}, coin {coin}")
            else:
                assert x == y*z
                if params == clock:
                    assert (mp < coin) == (r >= 9)
                    if r == 9:
                        print(f"Nine states on the clock tree: Fitch {mp}, leaf {coin}")
                else:
                    assert (mp, coin) == (F(38829, 400000), F(39, 400))
                    print(f"Jin's clock example: Fitch {mp}, leaf {coin}")

    for r in range(2, 12):
        parameters = (F(2, 3), F(3, 5), F(2, 7), F(3, 8))
        mp, coin = three_leaf_accuracies(r, *parameters)
        assert mp - coin == formula_gap(r, *parameters)
    for r in (9, 10, 20):
        z = F(2*r-7, 3*(r-5))
        x = F(r-8, 12*(r-2))
        mp, coin = three_leaf_accuracies(r, x, x/z, z)
        assert mp - coin == -F((r-1)*(r-8)**3, 648*r*r*(r-5)*(r-2))
    print("Unequal pendant edges and the sharp clock minimum verified")
