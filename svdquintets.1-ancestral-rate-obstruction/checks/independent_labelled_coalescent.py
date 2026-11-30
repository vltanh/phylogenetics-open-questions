#!/usr/bin/env python3
"""Independent numerical audit using full labelled coalescent partitions.

Unlike model.py, this calculation retains zero-charge lineages and uses a
matrix exponential, not the rational unlabelled/count recurrence.  It checks
the exact witness, not the universal theorem.  Requires NumPy and SciPy.
"""
from __future__ import annotations

import argparse
from functools import lru_cache
from itertools import combinations, product
import json
from math import comb, log
from pathlib import Path

import numpy as np
from scipy.linalg import expm

from model import actual_forward


TREE = (0, (1, (2, (3, 4, 1), 2), 3), 4)


def canonical(parts):
    return tuple(sorted(parts))


@lru_cache(None)
def coarsenings(parts):
    out = {parts}
    for i, j in combinations(range(len(parts)), 2):
        merged = canonical([x for k, x in enumerate(parts) if k not in (i, j)]
                           + [parts[i] | parts[j]])
        out.update(coarsenings(merged))
    return tuple(sorted(out, key=lambda p: (-len(p), p)))


def height(tree):
    return 0 if isinstance(tree, int) else tree[2]


def charge(mask, g):
    result = 0
    for i in range(5):
        if mask & (1 << i):
            result ^= g[i]
    return result


def merge_states(left, right):
    result = {}
    for a, pa in left.items():
        for b, pb in right.items():
            state = canonical(a + b)
            result[state] = result.get(state, 0.0) + pa * pb
    return result


def evolve(distribution, duration, mutation, g):
    mask = 0
    for part in next(iter(distribution)):
        mask |= part
    singletons = tuple(1 << i for i in range(5) if mask & (1 << i))
    states = coarsenings(singletons)
    lookup = {q: i for i, q in enumerate(states)}
    generator = np.zeros((len(states), len(states)))
    for row, q in enumerate(states):
        generator[row, row] = -comb(len(q), 2) - mutation * sum(
            charge(block, g) != 0 for block in q)
        for i, j in combinations(range(len(q)), 2):
            merged = canonical([x for k, x in enumerate(q) if k not in (i, j)]
                               + [q[i] | q[j]])
            generator[row, lookup[merged]] += 1.0
    initial = np.array([distribution.get(q, 0.0) for q in states])
    final = initial @ expm(duration * log(2) * generator)
    return dict(zip(states, final))


def labelled_fourier(g, ancestral_rate=2):
    if g[0] ^ g[1] ^ g[2] ^ g[3] ^ g[4]:
        return 0.0

    def subtree(tree):
        if isinstance(tree, int):
            return {(1 << tree,): 1.0}
        a, b, age = tree
        def ascend(child):
            rate = ancestral_rate if not isinstance(child, int) and child[2] == 3 else 1
            return evolve(subtree(child), age - height(child), rate, g)
        return merge_states(ascend(a), ascend(b))

    @lru_cache(None)
    def infinite_root(q):
        if len(q) == 1:
            return float(charge(q[0], g) == 0)
        denominator = comb(len(q), 2) + sum(charge(block, g) != 0 for block in q)
        total = 0.0
        for i, j in combinations(range(len(q)), 2):
            merged = canonical([x for k, x in enumerate(q) if k not in (i, j)]
                               + [q[i] | q[j]])
            total += infinite_root(merged)
        return total / denominator

    return sum(p * infinite_root(q) for q, p in subtree(TREE).items())


def run():
    errors = []
    controls = []
    for prefix in product(range(4), repeat=4):
        g = prefix + (prefix[0] ^ prefix[1] ^ prefix[2] ^ prefix[3],)
        exact = float(actual_forward(g, ancestral_rate=2))
        errors.append(abs(labelled_fourier(g, 2) - exact))
        # A separate clock control catches an incorrectly selected rate edge.
        clock = float(actual_forward(g, ancestral_rate=1))
        controls.append(abs(labelled_fourier(g, 1) - clock))
    assert max(errors) < 1e-12, max(errors)
    assert max(controls) < 1e-12, max(controls)
    return {
        "method": "full labelled partitions, zero-charge lineages retained, scipy.linalg.expm",
        "witness_characters": len(errors),
        "clock_control_characters": len(controls),
        "maximum_absolute_error": max(errors),
        "clock_maximum_absolute_error": max(controls),
        "tolerance": 1e-12,
        "status": "passed",
        "scope": "numerical audit of the exact witness; not Lean compilation or a universal proof",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    results = run()
    if args.write:
        Path(__file__).with_name("independent-labelled-results.json").write_text(
            json.dumps(results, indent=2) + "\n")
    print(json.dumps(results, indent=2))
