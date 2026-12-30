#!/usr/bin/env python3
"""Select a binary refinement on a path of unresolved vertices with pendant cherries."""

import argparse
import json
from itertools import product
from pathlib import Path

from radius_solver import character_score, validate, literal_tree, sankoff, MODE_NAMES


def cover(n, characters, fixed):
    if type(n) is not int or n < 0:
        raise ValueError("variables must be a nonnegative integer")
    if not isinstance(fixed, list) or any(type(v) is not int or not 0 <= v < n for v in fixed):
        raise ValueError("fixed must be a list of valid variable indices")
    pins = set(fixed)
    if len(pins) != len(fixed):
        raise ValueError("repeated fixed variable")
    parsed, owners, _ = validate(n, characters, pins)
    optimum, selected = None, None
    for assignment in product(range(3), repeat=len(fixed)):
        tests = [[m] * n for m in range(3)]
        for v, mode in zip(fixed, assignment):
            for row in tests:
                row[v] = mode
        buckets = [[0] * 3 for _ in range(n)]
        constant = 0
        for bits, owner in zip(parsed, owners):
            if owner is None:
                constant += character_score(bits, tests[2])
            else:
                for m in range(3):
                    buckets[owner][m] += character_score(bits, tests[m])
        modes = [min(range(3), key=row.__getitem__) for row in buckets]
        for v, mode in zip(fixed, assignment):
            modes[v] = mode
        value = constant + sum(min(row) for row in buckets)
        if optimum is None or value < optimum:
            optimum, selected = value, modes
    assert optimum == sum(character_score(bits, selected) for bits in parsed)
    return selected, optimum


def approximate(n, characters, q):
    if type(q) is not int or q < 1:
        raise ValueError("q must be a positive integer")
    if type(n) is not int or n < 0:
        raise ValueError("variables must be a nonnegative integer")
    parsed, _, radii = validate(n, characters, set(range(n)))
    if (2*q + 1) * max(radii, default=0) <= 2*n + 1:
        modes = [2] * n
        return modes, sum(character_score(bits, modes) for bits in parsed)
    return cover(n, characters, list(range(n)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    choice = parser.add_mutually_exclusive_group(required=True)
    choice.add_argument("--fixed", nargs="*", type=int, help="cover of all co-active pairs")
    choice.add_argument("--q", type=int, help="request total score ratio 1+1/q")
    parser.add_argument("--witnesses", action="store_true")
    args = parser.parse_args()
    try:
        data = json.loads(args.input.read_text())
        n, characters = data["variables"], data["characters"]
        if args.q is None:
            modes, score = cover(n, characters, args.fixed)
        else:
            modes, score = approximate(n, characters, args.q)
        report = {"score": score, "modes": modes, "mode_names": [MODE_NAMES[m] for m in modes]}
        if args.witnesses:
            nodes = literal_tree(modes)
            report["tree_nodes_postorder"] = nodes
            report["ancestral_witnesses"] = [sankoff(nodes, tuple(map(int, row)), True)
                                             for row in characters]
            assert sum(w["score"] for w in report["ancestral_witnesses"]) == score
        print(json.dumps(report, indent=2))
    except (ValueError, TypeError, KeyError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
