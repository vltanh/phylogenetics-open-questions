#!/usr/bin/env python3
"""Exact split, orthant, and path checks for the cross-level counterexamples."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from towering_paths import (compatible, nni_witness, restrict_partition, split,
                            split_lifts, squared_distance, unit_pair)


def preimage_groups(coords, retained):
    groups = defaultdict(list)
    for (kind, part), value in coords.items():
        if kind == "pendant":
            groups[kind, part].append(value)
        else:
            lower = restrict_partition(part, retained)
            if lower is not None:
                groups[kind, lower].append(value)
    return groups


def check_hierarchy():
    rng = Random(2519)
    for n in range(5, 16):
        witness = nni_witness(n, shift=Fraction(rng.randint(-3, 3), 2))
        p, q = witness.first_split, witness.second_split
        low, top = witness.retained, witness.universe
        assert not compatible(p, q, low)
        assert all(not compatible(a, b, top)
                   for a in split_lifts(p, low, top) for b in split_lifts(q, low, top))
        assert witness.distance_squared < min(
            length ** 2 for (kind, _), length in witness.first_shared.items()
            if kind == "pendant"
        )
        first = witness.point(Fraction(0), unit_pair(3, 4, 5))
        middle = witness.point(witness.star_time, unit_pair(3, 4, 5))
        middle_fraction = (1 + witness.star_time) / 2
        samples = []
        for angles in (unit_pair(3, 4, 5), unit_pair(5, 12, 13), unit_pair(8, 15, 17)):
            interior = witness.point(middle_fraction, angles)
            endpoint = witness.point(Fraction(1), angles)
            samples.append(interior)
            for coords in (first, interior, endpoint):
                splits = [part for (kind, part), length in coords.items()
                          if kind == "internal" and length > 0]
                assert len(splits) == n - 3
                assert all(compatible(a, b, top) for a, b in combinations(splits, 2))

            a = witness.star_time
            assert squared_distance(first, middle) == a**2 * witness.distance_squared
            assert squared_distance(middle, endpoint) == (1 - a)**2 * witness.distance_squared
            assert squared_distance(middle, interior) == (middle_fraction - a)**2 * witness.distance_squared

            projected = preimage_groups(endpoint, low)
            assert sum(value**2 for value in projected["internal", q]) == witness.second_radius**2
            assert all(sum(x*x for x in projected[kind, split(key, low)]) == value**2
                       for (kind, key), value in witness.second_shared.items()
                       if kind == "internal")
            assert endpoint["pendant", top ^ low] == 0
        assert all(squared_distance(a, b) > 0 for a, b in combinations(samples, 2))
        assert all(all(length > 0 for length in member.values()) for member in samples)


if __name__ == "__main__":
    check_hierarchy()
    try:
        nni_witness(5, shift=Fraction(20))
    except ValueError:
        pass
    else:
        raise AssertionError("a shift exceeding the strict pendant bound was accepted")
    print("PASS: incompatible lifts and exact segment lengths for 5–15 labels, with three inequivalent lifts per pair")
