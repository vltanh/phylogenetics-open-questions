#!/usr/bin/env python3
"""Audit the compatibility mass with the full labelled-partition MSC.

The generator is built from the two species-population partitions in each
epoch. A true-model merger incompatible with the older model kills the path.
No three-state chain or precomputed merger-history coefficients are used.
This numerical audit requires NumPy and SciPy; it is not a formal proof.
"""
from __future__ import annotations

import argparse
from functools import lru_cache
from itertools import combinations, product
import json
from math import exp
from pathlib import Path

import numpy as np
from scipy.linalg import expm


START = (1, 2, 4, 8)


@lru_cache(None)
def coarsenings(parts):
    found = {parts}
    for i, j in combinations(range(len(parts)), 2):
        merged = tuple(sorted([x for k, x in enumerate(parts) if k not in (i, j)]
                              + [parts[i] | parts[j]]))
        found.update(coarsenings(merged))
    return tuple(sorted(found, key=lambda p: (-len(p), p)))


STATES = coarsenings(START)
INDEX = {q: i for i, q in enumerate(STATES)}


def populations(age, cherry_age, root_age, cherries):
    if age < cherry_age:
        return START
    if age < root_age:
        return cherries
    return (15,)


def same_population(a, b, pops):
    union = a | b
    return any(union & pop == union for pop in pops)


def compatibility_by_partition_generator(rate, tau, eta, delta):
    assert rate > 0 and tau > 0 and delta >= eta > 0
    young_root = tau + eta
    old_cherry = tau + delta
    old_root = young_root + delta
    times = sorted(set((0.0, tau, young_root, old_cherry, old_root)))
    distribution = np.zeros(len(STATES))
    distribution[INDEX[START]] = 1.0
    for left, right in zip(times, times[1:]):
        age = (left + right) / 2
        young = populations(age, tau, young_root, (3, 12))
        old = populations(age, old_cherry, old_root, (5, 10))
        generator = np.zeros((len(STATES), len(STATES)))
        for row, state in enumerate(STATES):
            for i, j in combinations(range(len(state)), 2):
                if not same_population(state[i], state[j], young):
                    continue
                generator[row, row] -= rate
                if same_population(state[i], state[j], old):
                    merged = tuple(sorted([x for k, x in enumerate(state) if k not in (i, j)]
                                          + [state[i] | state[j]]))
                    generator[row, INDEX[merged]] += rate
        distribution = distribution @ expm((right - left) * generator)
    return float(distribution.sum())


def paper_mass(rate, eta, delta):
    return (exp(3 * rate * eta - 6 * rate * delta) / 5
            + exp(rate * eta - 6 * rate * delta) / 3
            + 7 * exp(-2 * rate * eta - 6 * rate * delta) / 15)


def run():
    errors = []
    powers = []
    for rate, tau, eta, multiple in product((0.5, 1.0, 2.0), (0.4, 1.0),
                                          (0.01, 0.1, 0.3), (1, 2, 4)):
        delta = multiple * eta
        actual = compatibility_by_partition_generator(rate, tau, eta, delta)
        expected = paper_mass(rate, eta, delta)
        errors.append(abs(actual - expected))
        assert 0 < actual < 1
        for loci in (1, 2, 5):
            powers.append(abs(actual ** loci - expected ** loci))
    assert max(errors) < 1e-12
    assert max(powers) < 1e-12
    return {
        "method": "full 15 labelled-partition generator with model-specific population membership",
        "parameter_cases": len(errors),
        "multilocus_checks": len(powers),
        "maximum_absolute_error": max(errors),
        "multilocus_maximum_absolute_error": max(powers),
        "tolerance": 1e-12,
        "status": "passed",
        "scope": "numerical check of exact support-mass formula, not Lean compilation",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = run()
    if args.write:
        Path(__file__).with_name("independent-msc-results.json").write_text(
            json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
