"""Exact rational checks on synthetic JC quartet laws and the two statistics."""

from fractions import Fraction
from itertools import combinations, product
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))

from quartet import (PATTERNS, SPLITS, character, expected_character, infer_cm,
                     infer_ncm, jc_law, mixed_law)


def fourier_vector(law):
    return {
        tags: sum(
            probability * prod(character(tag, state) for tag, state in zip(tags, pattern))
            for pattern, probability in law.items()
        )
        for tags in PATTERNS
    }


def check_laws():
    delta = Fraction(1, 9)
    low = Fraction(1, 8)
    high = 2 * low
    internal = 1 - delta
    cm_laws = [jc_law(split, (low,) * 4, internal) for split in SPLITS]
    ncm_laws = [mixed_law(split, low, high) for split in SPLITS]
    min_pattern = Fraction(5, 32) ** 4
    for law in cm_laws + ncm_laws:
        assert sum(law.values()) == 1
        assert min(law.values()) >= min_pattern
    for laws, expected_two, expected_four in (
        (cm_laws, delta * low**2, delta * low**4),
        (ncm_laws, 0, delta * (low * high)**2),
    ):
        transforms = [fourier_vector(law) for law in laws]
        for left, right in combinations(range(3), 2):
            sqdist = sum((laws[left][p] - laws[right][p])**2 for p in PATTERNS)
            assert sqdist == Fraction(12, 256) * (expected_two**2 + expected_four**2)
            counts = {2: 0, 4: 0}
            for tags in PATTERNS:
                labels = sum(a != 0 for a in tags)
                diff = abs(transforms[left][tags] - transforms[right][tags])
                if diff:
                    assert diff == {2: expected_two, 4: expected_four}[labels]
                    counts[labels] += 1
            assert counts == {2: 12 if expected_two else 0, 4: 12}
    print("All six pairs of synthetic laws have the exact stated Fourier differences and squared distances")


def check_fourier():
    params = (
        ((Fraction(1, 8), Fraction(3, 4), Fraction(1, 8), Fraction(3, 4)), Fraction(1, 8)),
        ((Fraction(3, 4), Fraction(1, 6), Fraction(1, 4), Fraction(3, 5)), Fraction(3, 4)),
    )
    for split in SPLITS:
        for pendants, internal in params:
            law = jc_law(split, pendants, internal)
            direct = fourier_vector(law)
            for tags in PATTERNS:
                assert direct[tags] == expected_character(tags, split, pendants, internal)
    print("1536 closed-form Fourier coordinates match direct hidden-state summation")


def check_margin():
    rho = Fraction(1, 8)
    delta = Fraction(1, 4)
    error = delta * rho**2 / 8
    grid = (rho, Fraction(1, 3), 1 - delta)
    pair_order = tuple(pair for split in SPLITS for pair in split)
    checked = 0
    for split in SPLITS:
        for pendants in product(grid, repeat=4):
            for internal in (rho, 1 - delta):
                values = {}
                for i, j in pair_order:
                    tags = tuple(int(k in (i, j)) for k in range(4))
                    values[i, j] = expected_character(tags, split, pendants, internal)
                for signs in product((-1, 1), repeat=6):
                    estimates = {pair: values[pair] + s * error for pair, s in zip(pair_order, signs)}
                    assert max(SPLITS, key=lambda cand: prod(estimates[p] for p in cand)) == split
                    checked += 1
    print(f"{checked} perturbed CM score comparisons retain the true split")


def check_estimators():
    for split in SPLITS:
        _, (k, l) = split
        # Take all pairs of equal-within-cherry states in a balanced block.
        sites = []
        for a in range(4):
            for b in range(4):
                pattern = [a] * 4
                pattern[k] = pattern[l] = b
                sites.append(pattern)
        assert infer_cm(sites) == split
        assert infer_ncm(sites) == split
    print("Both reconstruction scans recover all three splits on synthetic inputs")


if __name__ == "__main__":
    check_laws()
    check_fourier()
    check_margin()
    check_estimators()
