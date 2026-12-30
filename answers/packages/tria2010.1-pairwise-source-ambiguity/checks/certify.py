"""Check a positive pairwise mimic, its NNI graft, and the raw quartet reversal."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

PAIRS = tuple(combinations(range(4), 2))
A = frozenset((0, 1))
B = frozenset((0, 2))


def pair_vector(pendants, internal, side):
    return {
        (i, j): pendants[i] * pendants[j] * (internal if (i in side) != (j in side) else 1)
        for i, j in PAIRS
    }


def recover_squared(r):
    ab, ac, ad, bc, bd, cd = (r[p] for p in PAIRS)
    assert ac * bd == ad * bc
    return (ab * ac / bc, ab * bc / ac, cd * ac / ad, cd * ad / ac), ac * bd / (ab * cd)


def smallest_slack(r):
    ab, ac, ad, bc, bd, cd = (r[p] for p in PAIRS)
    return min(
        *r.values(), bc - ab * ac, ac - ab * bc, ad - cd * ac, ac - cd * ad, ab * cd - ac * bd
    )


def source_example():
    pendants = (Q(9, 10), Q(1, 10), Q(9, 10), Q(1, 10))
    internal = Q(4, 5)
    orig = pair_vector(pendants, internal, A)
    outgroup_fidelity = Q(799999, 1000000)
    k = Q(1, 16)
    c = outgroup_fidelity
    weight = internal / k * (4 - 5 * c) / (4 * (1 - c**2))
    target = pair_vector(
        tuple(p * scale for p, scale in zip(pendants, (Q(1, 2), Q(1, 4), Q(1, 4), Q(1, 2)))),
        c,
        B,
    )
    source = {p: (orig[p] - weight * target[p]) / (1 - weight) for p in PAIRS}
    assert 0 < weight < smallest_slack(orig) / 8
    recovered_pendants, recovered_internal = recover_squared(source)
    assert all(0 < w < 1 for w in (*recovered_pendants, recovered_internal))
    assert pair_vector(recovered_pendants, recovered_internal, A) == {
        p: value**2 for p, value in source.items()
    }
    return orig, source, target, weight


def pattern_law(r, fourth):
    return {
        signs: (1 + sum(r[i, j] * signs[i] * signs[j] for i, j in PAIRS) + fourth * prod(signs))
        / 16
        for signs in product((-1, 1), repeat=4)
    }


def verify():
    orig, source, other, weight = source_example()
    mixture = {p: (1 - weight) * source[p] + weight * other[p] for p in PAIRS}
    assert orig == mixture
    sums = [
        1 - (orig[i, j] + orig[k, ell]) / 2
        for i, j, k, ell in ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))
    ]
    assert sums == [Q(91, 100), Q(672, 1000), Q(928, 1000)]
    orig_fourth = orig[0, 1] * orig[2, 3]
    source_fourth = source[0, 1] * source[2, 3]
    other_fourth = other[0, 2] * other[1, 3]
    mixed_fourth = (1 - weight) * source_fourth + weight * other_fourth
    assert mixed_fourth > orig_fourth
    original_law = pattern_law(orig, orig_fourth)
    source_law = pattern_law(source, source_fourth)
    other_law = pattern_law(other, other_fourth)
    mixture_law = {
        s: (1 - weight) * source_law[s] + weight * other_law[s] for s in original_law
    }
    for model in (original_law, source_law, other_law, mixture_law):
        assert sum(model.values()) == 1 and all(p > 0 for p in model.values())
    assert original_law != mixture_law
    for size in range(1, 4):
        for indices in combinations(range(4), size):
            for assignment in product((-1, 1), repeat=size):
                matches = [
                    s for s in original_law if tuple(s[i] for i in indices) == assignment
                ]
                assert sum(original_law[s] for s in matches) == sum(
                    mixture_law[s] for s in matches
                )

    # Graft a two-leaf subtree in each of the first two arms.
    arm = (0, 0, 1, 1, 2, 3)
    pendant = (Q(3, 4), Q(2, 3), Q(3, 5), Q(1, 2), Q(1), Q(1))

    def graft(r, i, j):
        return pendant[i] * pendant[j] * (1 if arm[i] == arm[j] else r[arm[i], arm[j]])

    for i, j in combinations(range(6), 2):
        assert graft(orig, i, j) == (1 - weight) * graft(source, i, j) + weight * graft(
            other, i, j
        )

    print(f"Verified positive quartet and six-leaf graft at alternative weight {weight}.")
    print("Verified all binary marginals through three leaves and the unequal fourth moment.")


if __name__ == "__main__":
    verify()
