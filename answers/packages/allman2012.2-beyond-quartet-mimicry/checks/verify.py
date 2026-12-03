"""Check the four-class CFN witness and rational five-leaf grid mimics."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

from construction import compress, grid_mixture, law_moments, pattern_mass


def cfn_moment(mask, pendant, internals):
    if mask.bit_count() % 2:
        return Q(0)
    return prod(f for i, f in enumerate(pendant) if mask & (1 << i)) * prod(
        f for side, f in internals if (side & mask).bit_count() % 2
    )



def direct_pattern_mass(p, n, root, branches, pattern):
    """Marginalize the ordinary two-state Markov law over internal states."""
    state_mass = (1 - p, p)
    vertices = 1 + max(j for a, b, _ in branches for j in (a, b))
    result = Q(0)
    leaf_states = [(pattern >> i) & 1 for i in range(n)]
    for internal_states in product((0, 1), repeat=vertices - n):
        states = leaf_states + list(internal_states)
        result += state_mass[states[root]] * prod(
            f * int(states[a] == states[b]) + (1 - f) * state_mass[states[b]]
            for a, b, f in branches
        )
    return result

def seed():
    weight = Q(5117, 64112)
    classes = (
        (weight, (Q(1, 6),) * 4, Q(38, 43)),
        (1 - weight, (Q(5, 6), Q(1, 15), Q(1, 3), Q(1, 4)), Q(430, 437)),
    )
    moments = [sum(w * cfn_moment(a, x, [(3, f)]) for w, x, f in classes)
               for a in range(16)]
    m12, m13, m14, m23, m24, m34 = (
        moments[(1 << i) | (1 << j)] for i, j in combinations(range(4), 2)
    )
    assert moments[15] == m13 * m24
    assert m12 * m34 == m14 * m23
    squares = (m13 * m12 / m23, m24 * m12 / m14, m13 * m23 / m12, m24 * m14 / m12)
    inter = m12 * m34 / (m13 * m24)
    assert all(0 < f < 1 for f in squares + (inter,))
    for a in range(16):
        if a.bit_count() % 2 == 0:
            assert moments[a] ** 2 == cfn_moment(a, squares, [(5, inter)])
    return classes, moments, squares, inter


def check_six_leaves():
    classes, m, squares, inter = seed()
    e = Q(2, 3)
    source_splits, target_splits = {3, 7, 24}, {5, 7, 40}
    assert len(source_splits - target_splits) == 2
    moments = []
    for mask in range(64):
        left, right = mask & 7, mask >> 3
        moments.append(sum(
            w * w2 * cfn_moment(mask, x[:3] + x2[:3], [(3, f), (7, e * x[3] * x2[3]), (24, f2)])
            for (w, x, f), (w2, x2, f2) in product(classes, repeat=2)
        ))
        # Condition on the two stationary attachment states; odd groups add their anchor.
        odd = left.bit_count() % 2
        if mask.bit_count() % 2 == 0:
            target = e ** odd * m[left | (odd << 3)] * m[right | (odd << 3)]
            assert moments[-1] == target
            assert target ** 2 == cfn_moment(
                mask, squares[:3] + squares[:3], [(5, inter), (7, (e * squares[3]) ** 2), (40, inter)]
            )
        else:
            assert moments[-1] == 0
    # The sign-moment Walsh inverse gives all 64 pattern probabilities.
    law = [sum(value * (-1) ** ((mask & pattern).bit_count()) for mask, value in enumerate(moments)) / 64
           for pattern in range(64)]
    assert all(v > 0 for v in law) and sum(law) == 1
    for pattern, expected in enumerate(law):
        exact = Q(0)
        for (w, x, f), (w2, x2, f2) in product(classes, repeat=2):
            branches = [(7, 6, f), (7, 8, e * x[3] * x2[3]), (8, 9, f2)]
            branches += [(node, leaf, fidelity) for leaf, (node, fidelity) in enumerate(
                zip((6, 6, 7, 9, 9, 8), x[:3] + x2[:3])
            )]
            exact += w * w2 * direct_pattern_mass(Q(1, 2), 6, 7, branches, pattern)
        assert exact == expected
    return len(law)


def check_grid():
    n = 5
    internal = Q(999999, 1000000)
    source = [(3, internal), (7, internal)]
    target = [(6, internal), (14, internal)]
    assert not {s for s, _ in source} & {s for s, _ in target}
    center = (Q(1, 2),) * n
    lo, hi = (Q(1, 4),) * n, (Q(3, 4),) * n

    for p, expected in ((Q(1, 2), 16), (Q(1, 3), 27)):
        full = grid_mixture(p, source, target, center, center, lo, hi)
        assert all(w > 0 for w, _ in full) and sum(w for w, _ in full) == 1
        factors = law_moments(p, center, target)
        compact = compress(full, p, source)
        assert len(compact) <= expected
        for mixture in (full, compact):
            mixed = tuple(sum(w * v for w, v in zip((w for w, _ in mixture), terms))
                          for terms in zip(*(law_moments(p, x, source) for _, x in mixture)))
            assert mixed == factors and sum(w for w, _ in mixture) == 1
            masses = [pattern_mass(p, mixed, mask) for mask in range(1 << n)]
            assert all(v > 0 for v in masses) and sum(masses) == 1
            branches = [(6, 5, internal), (6, 7, internal)]
            branches += [(node, leaf, center[leaf])
                         for leaf, node in enumerate((7, 5, 5, 6, 7))]
            assert masses == [direct_pattern_mass(p, n, 6, branches, mask)
                              for mask in range(1 << n)]
        print(f"p={p}: 5 leaves, {len(full)} positive grid classes, {len(compact)} classes after reduction")


if __name__ == "__main__":
    print(f"Verified all {check_six_leaves()} patterns of the explicit four-class CFN example.")
    check_grid()
