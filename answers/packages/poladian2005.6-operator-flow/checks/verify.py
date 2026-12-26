"""Enumerate exact row moments and check quartet flows using rational arithmetic."""
from fractions import Fraction
from itertools import product

from quartets import mask_probability, transition


def verify_row_moments():
    masks = tuple(product((False, True), repeat=4))
    assert sum(map(mask_probability, masks)) == 1

    def inherited(mask, i, j):
        return int(mask[i]) + int(mask[j]) - 1

    assert sum(mask_probability(m) for m in masks if m[0] != m[1]) == Fraction(1, 3)
    assert sum(mask_probability(m) * inherited(m, 0, 1) for m in masks) == 0
    for other, target in [((0, 2), Fraction(1, 2)), ((2, 3), Fraction(1, 3))]:
        value = sum(
            mask_probability(m) * inherited(m, 0, 1) * inherited(m, *other)
            for m in masks
        )
        assert value == target


def verify_sibling_dispersion():
    # Parents differ by one unit in a single coordinate. Conditional on blending,
    # the child draws are uniform on an interval of width 3.
    coordinate_var = Fraction(3**2, 12)
    mixed = Fraction(1, 3)
    assert (1 - mixed) + mixed * (4 * coordinate_var) == Fraction(5, 3)
    assert (1 - mixed) + mixed * (2 * coordinate_var) == Fraction(7, 6)
    assert (1 - mixed) + mixed * 0 == Fraction(2, 3)


def verify_quartet_flows():
    # All distances with repair-free support in [15,27].
    x = (19, 20, 24, 20, 20, 20)
    y = (23, 20, 24, 20, 20, 20)
    assert transition(x, x) == (1, 0, 0)
    assert transition(y, y) == (0, 1, 0)
    assert transition(x, y) == transition(y, x) == (Fraction(17, 36), Fraction(19, 36), 0)
    marginal = (Fraction(35, 72), Fraction(37, 72), 0)
    assert 1 - sum(p * p for p in marginal) == Fraction(1, 2) - Fraction(1, 2592)

    # Additive parents from pendant lengths (10,10,10,10) and (11,10,10,10).
    a = (20, 21, 21, 21, 21, 20)
    b = (21, 22, 22, 21, 21, 20)
    assert transition(a, a) == transition(b, b) == (1, 0, 0)
    offspring = transition(a, b)
    assert offspring == (Fraction(398, 405), Fraction(7, 810), Fraction(7, 810))
    assert sum(offspring) == 1
    print("Additive-parent cross-pair probabilities:", *offspring)

    # Deterministic and mixed-atom ties use split priority.
    all_equal = (20,) * 6
    assert transition(all_equal, all_equal) == (1, 0, 0)
    assert transition((19, 20, 20, 20, 20, 20), (21, 20, 20, 20, 20, 20)) == (
        Fraction(1, 2), Fraction(1, 2), 0
    )


if __name__ == "__main__":
    verify_row_moments()
    verify_sibling_dispersion()
    verify_quartet_flows()
    print("Exact row moments and quartet transition examples verified.")
