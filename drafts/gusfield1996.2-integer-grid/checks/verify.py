from fractions import Fraction as F
from itertools import combinations, product
from random import Random
from grid import (
    envelope,
    gap_dp,
    guarded_strings,
    lattice_witness,
    line_residue,
    mesh_witness,
    miss_distribution,
    strip_counts,
    unit_guarded_strings,
)


def ordinary_alignment_checks():
    cases = 0
    for j_count in range(4):
        for thresholds in combinations(range(1, 5), j_count):
            left, right, H = guarded_strings(thresholds)
            for x, y in product((0, F(1, 3), 1, 2, F(5, 2)), (0, F(2, 3), 1, 3)):
                assert gap_dp(left, right, H, x, y) == envelope(thresholds, H, x, y)
                cases += 1
    return cases


def fixed_matrix_checks():
    count = 0
    for levels in ((), (1,), (2,), (1, 1), (1, 2)):
        left, right, guard = unit_guarded_strings(levels)
        for x, y in (
            (0, 0),
            (0, 1),
            (1, 0),
            (2, 2),
            (F(1, 3), F(1, 3)),
            (F(3, 4), F(1, 2)),
        ):
            for free_ends in (False, True):
                assert gap_dp(left, right, 1, x, y, free_ends) == guard + sum(
                    max(0, 2 * (j - x - y)) for j in levels
                )
                count += 1
    for U in range(1, 8):
        for i in range(1, 4):
            for j in range(1, 4):
                assert abs(i * (U + 1) - j * (U + 1)) > U or i == j
    return count


def geometry_checks():
    rng = Random(1996)
    box = [(1, 0, 5), (-1, 0, 5), (0, 1, 5), (0, -1, 5)]
    for _ in range(200):
        rows = box.copy()
        for _ in range(6):
            a, b = rng.choices(range(-4, 5), k=2)
            if (a, b) != (0, 0):
                rows.append((a, b, rng.randrange(1, 10)))
        # Shift the origin strictly inside each polygon to test nonintegral vertices.
        u, v = rng.choices(range(-10, 11), k=2)
        shifted = [(3 * a, 3 * b, 3 * c + a * u + b * v) for a, b, c in rows]
        for scale in (1, 2):
            hit = lattice_witness(shifted, -10 * scale, 10 * scale, scale)
            oracle = any(
                all(a * i + b * j < c * scale for a, b, c in shifted)
                for i, j in product(range(-10 * scale, 10 * scale + 1), repeat=2)
            )
            assert (hit is not None) == oracle
            if hit:
                assert all(a * hit[0] + b * hit[1] < c for a, b, c in shifted)
        center, scale, witness = mesh_witness(shifted)
        assert all(
            a * center[0] + b * center[1] < c and a * witness[0] + b * witness[1] < c
            for a, b, c in shifted
        )
        assert all((v * scale).denominator == 1 for v in witness)
    for a, b in product(range(-4, 5), repeat=2):
        if a or b:
            for c in range(-12, 13):
                assert line_residue(a, b, c) == any(
                    a * x + b * y == c for x, y in product(range(-24, 25), repeat=2)
                )
    return 200


def probability_checks():
    for M in range(2, 9):
        for p in (F(1, 4), F(1, 2), F(3, 4)):
            mass = EC = EZ = 0
            exact = {}
            for internal in product((0, 1), repeat=M - 1):
                prob = p ** sum(internal) * (1 - p) ** (M - 1 - sum(internal))
                levels = [2] + [i + 3 for i, v in enumerate(internal) if v] + [2 + M]
                c, z = strip_counts(levels)
                # Direct grid enumeration in a square containing all thresholds.
                hi = M + 4
                missed = sum(
                    not any(a < i + j < b for i, j in product(range(1, hi), repeat=2))
                    for a, b in zip(levels, levels[1:])
                )
                assert z == missed
                exact[c + 2, z] = exact.get((c + 2, z), 0) + prob
                mass += prob
                EC += c * prob
                EZ += z * prob
            assert exact == miss_distribution(M, p)
            assert (mass, EC, EZ) == (1, 1 + (M - 1) * p, 2 * p + (M - 2) * p * p)
    return 21


if __name__ == "__main__":
    print(ordinary_alignment_checks(), "affine-gap DP comparisons")
    print(fixed_matrix_checks(), "four-symbol unit matrix alignment comparisons")
    print(
        geometry_checks(), "bounded polygon tests on two grids plus line-residue checks"
    )
    print(
        probability_checks(),
        "exact Bernoulli models with all threshold sets enumerated",
    )
