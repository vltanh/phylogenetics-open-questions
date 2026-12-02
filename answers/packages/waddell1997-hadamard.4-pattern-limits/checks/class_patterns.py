#!/usr/bin/env python3
"""Compute all possible limiting pattern laws of a finite rational HMM."""

import argparse
import json
from fractions import Fraction


def distribution(values, size):
    """Convert a vector of rational literals and check its probability mass."""
    converted = tuple(Fraction(value) for value in values)
    if len(converted) != size or min(converted, default=-1) < 0 or sum(converted) != 1:
        raise ValueError("Expected a nonnegative rational vector of unit mass")
    return converted


def closed_classes(transition, initial):
    """Return the reachable closed SCCs of the positive-transition graph."""
    size = len(transition)
    reach = [[i == j or transition[i][j] > 0 for j in range(size)] for i in range(size)]
    for intermediary in range(size):
        for start in range(size):
            if reach[start][intermediary]:
                for end in range(size):
                    reach[start][end] |= reach[intermediary][end]

    visited = set()
    for state in range(size):
        if state in visited:
            continue
        component = tuple(j for j in range(size) if reach[state][j] and reach[j][state])
        visited.update(component)
        if sum(reach[state]) != len(component):
            continue
        if any(mass > 0 and reach[start][state] for start, mass in enumerate(initial)):
            yield component


def stationary(transition, states):
    """Solve the stationary equations on one closed irreducible class."""
    size = len(states)
    rows = [
        [transition[source][target] - (source == target) for source in states]
        + [Fraction(0)]
        for target in states[:-1]
    ]
    rows.append([Fraction(1)] * (size + 1))
    for column in range(size):
        pivot = next(row for row in range(column, size) if rows[row][column])
        rows[column], rows[pivot] = rows[pivot], rows[column]
        divisor = rows[column][column]
        rows[column] = [entry / divisor for entry in rows[column]]
        for row in range(size):
            if row != column and rows[row][column]:
                multiple = rows[row][column]
                rows[row] = [
                    value - multiple * pivot_value
                    for value, pivot_value in zip(rows[row], rows[column])
                ]
    return tuple(row[-1] for row in rows)


def class_patterns(transition, initial, emissions):
    """Map each reachable closed class to its exact limiting observed law."""
    size = len(transition)
    initial = distribution(initial, size)
    transition = tuple(distribution(row, size) for row in transition)
    if len(emissions) != size:
        raise ValueError("Expected one emission row per hidden state")
    pattern_count = len(emissions[0])
    emissions = tuple(distribution(row, pattern_count) for row in emissions)

    result = {}
    for states in closed_classes(transition, initial):
        weights = stationary(transition, states)
        result[states] = tuple(
            sum(weight * emissions[state][pattern] for state, weight in zip(states, weights))
            for pattern in range(pattern_count)
        )
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON with transition, initial, emissions and optional target")
    args = parser.parse_args()
    with open(args.input, encoding="utf-8") as source:
        data = json.load(source, parse_float=Fraction)
    results = class_patterns(data["transition"], data["initial"], data["emissions"])
    output = {
        "classes": [
            {"states": states, "pattern_law": [str(value) for value in law]}
            for states, law in results.items()
        ],
        "deterministic_limit": len(set(results.values())) == 1,
    }
    if "target" in data:
        target = distribution(data["target"], len(data["emissions"][0]))
        output["matches_target"] = all(law == target for law in results.values())
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
