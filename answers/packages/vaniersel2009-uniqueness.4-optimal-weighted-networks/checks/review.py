#!/usr/bin/env python3
"""Check exact rational constraints against enumerated display profiles."""

from fractions import Fraction
from itertools import combinations, product
from random import Random

from constrained import constrained_optimum
from exact import histogram, rank_two_three
from graphs import switched_mask
from oracle import four_profiles


def observations(taxa, scores):
    triples = tuple((b, c, a) for a, b, c in combinations(taxa, 3))
    resolutions = tuple(
        triplet for b, c, a in triples
        for triplet in ((b, c, a), (a, c, b), (a, b, c))
    )
    data = [(a, b, c, score) for (a, b, c), score in zip(resolutions, scores)]
    # Cancel a repeated reversed-cherry observation with a different denominator.
    a, b, c = resolutions[0]
    correction = Fraction(1, 2147483647)
    data.extend(((a, b, c, correction), (b, a, c, -correction)))
    return resolutions, data


def check_instance(taxa, level, profiles, weights, required, forbidden):
    labels, data = observations(taxa, weights)
    required_labels = [label for i, label in enumerate(labels) if (required >> i) & 1]
    forbidden_labels = [label for i, label in enumerate(labels) if (forbidden >> i) & 1]
    allowed = [profile for profile in profiles
               if (profile & required) == required and not (profile & forbidden)]

    def value(profile):
        return sum(w for i, w in enumerate(weights) if (profile >> i) & 1)

    result = constrained_optimum(taxa, level, data, required_labels, forbidden_labels)
    if not allowed:
        assert result is None
        return False
    score, (root, arcs) = result
    displayed = switched_mask(len(taxa), root, arcs)
    assert displayed in allowed
    assert score == value(displayed) == max(map(value, allowed))
    return True


if __name__ == "__main__":
    for level, profiles in enumerate((histogram(3, "tree"), histogram(3, "reduced"),
                                      rank_two_three())):
        for required, forbidden in product(range(8), repeat=2):
            weights = (Fraction(-3, 17), Fraction(5, 19), Fraction(-1, 23))
            check_instance(range(3), level, profiles, weights, required, forbidden)

    profiles = four_profiles()
    rng = Random(839)
    statuses = set()
    for denominator in (17, 101, 65537):
        for _ in range(12):
            weights = tuple(Fraction(rng.randint(-15, 15), denominator + i) for i in range(12))
            required = rng.randrange(1 << 12) & rng.randrange(1 << 12)
            forbidden = rng.randrange(1 << 12) & rng.randrange(1 << 12)
            statuses.add(check_instance(range(4), 2, profiles, weights, required, forbidden))
    assert statuses == {False, True}
    print("Exact rational scores and hard decisions agree with enumerated display profiles")
