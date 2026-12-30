"""Recover binary-switching coordinates and rates from an exact matrix.

An example input is {"transition": [["a/b", ...], ...], "base": 0}.
The state order can be arbitrary. Arithmetic and all comparisons are exact.
Supply a transition matrix as input. Certification takes O(K^3) rational
operations for K hidden states, exponential in the reticulation count.
"""

from __future__ import annotations

import argparse
import json
from fractions import Fraction
from itertools import product
from math import prod
from pathlib import Path


def square(matrix):
    """Ordinary matrix multiplication."""
    size = len(matrix)
    return [
        [
            sum((matrix[x][z] * matrix[z][y] for z in range(size)), Fraction())
            for y in range(size)
        ]
        for x in range(size)
    ]


def cube_matrix(rates, states=None):
    rates = tuple(map(Fraction, rates))
    if states is None:
        states = list(product((0, 1), repeat=len(rates)))
    return [
        [
            prod(
                (p if a != b else 1 - p for p, a, b in zip(rates, x, y)),
                start=Fraction(1),
            )
            for y in states
        ]
        for x in states
    ]


def recover_nonhalf(transition, base=0):
    matrix = [list(map(Fraction, row)) for row in transition]
    size = len(matrix)
    if not size or any(len(row) != size for row in matrix):
        raise ValueError("transition must be a nonempty square matrix")
    if size & (size - 1):
        raise ValueError("the number of states must be a power of two")
    if not 0 <= base < size:
        raise ValueError("base state is out of range")
    if any(value <= 0 for row in matrix for value in row):
        raise ValueError("this certificate requires strictly positive entries")
    if any(sum(row) != 1 for row in matrix):
        raise ValueError("transition rows must sum to one")
    if any(matrix[x][y] != matrix[y][x] for x in range(size) for y in range(size)):
        raise ValueError("transition must be symmetric")
    squared = square(matrix)

    def between(x, y, z):
        return squared[x][z] * squared[z][y] == squared[x][x] * squared[x][y]

    neighbors = [
        y
        for y in range(size)
        if y != base
        and all(z in (base, y) or not between(base, y, z) for z in range(size))
    ]
    dimension = size.bit_length() - 1
    if len(neighbors) != dimension:
        raise ValueError("square-kernel intervals do not give the required cube degree")
    rates = [
        matrix[base][y] / (matrix[base][base] + matrix[base][y]) for y in neighbors
    ]
    if any(not 0 < p < 1 or p == Fraction(1, 2) for p in rates):
        raise ValueError("recovered rates must be interior and different from one half")
    coordinates = [
        tuple(int(between(base, y, v)) for v in neighbors) for y in range(size)
    ]
    if len(set(coordinates)) != size:
        raise ValueError(
            "interval coordinates are not a bijection onto the binary cube"
        )
    reconstructed = cube_matrix(rates, coordinates)
    if reconstructed != matrix:
        raise ValueError(
            "the recovered product kernel does not reconstruct the input matrix"
        )
    return {
        "dimension": dimension,
        "base": base,
        "neighbors": neighbors,
        "rates": rates,
        "coordinates": coordinates,
        "exact_reconstruction": True,
    }


def recover(transition, base=0):
    """Quotient identical rows, recover the non-half cube, then restore fair bits.

    Fair-coordinate labels are chosen arbitrarily within each row class. The number
    of fair coordinates is identifiable. Their wiring can vary within each class.
    """
    matrix = [list(map(Fraction, row)) for row in transition]
    size = len(matrix)
    if not size or any(len(row) != size for row in matrix):
        raise ValueError("transition must be a nonempty square matrix")
    if size & (size - 1):
        raise ValueError("the number of states must be a power of two")
    if not 0 <= base < size:
        raise ValueError("base state is out of range")
    if any(value <= 0 for row in matrix for value in row):
        raise ValueError("this certificate requires strictly positive entries")
    if any(sum(row) != 1 for row in matrix):
        raise ValueError("transition rows must sum to one")
    if any(matrix[x][y] != matrix[y][x] for x in range(size) for y in range(size)):
        raise ValueError("transition must be symmetric")
    grouped = {}
    for state, row in enumerate(matrix):
        grouped.setdefault(tuple(row), []).append(state)
    classes = list(grouped.values())
    class_size = len(classes[0])
    if class_size & (class_size - 1) or any(
        len(group) != class_size for group in classes
    ):
        raise ValueError("row classes must have the same power-of-two size")
    half_dimension = class_size.bit_length() - 1
    quotient = [
        [sum(matrix[group[0]][y] for y in target) for target in classes]
        for group in classes
    ]
    base_class = next(i for i, group in enumerate(classes) if base in group)
    core = recover_nonhalf(quotient, base_class)
    coordinates = [None] * size
    for i, group in enumerate(classes):
        ordered = ([base] + [y for y in group if y != base]) if base in group else group
        for label, state in enumerate(ordered):
            fair_bits = tuple((label >> j) & 1 for j in range(half_dimension))
            coordinates[state] = core["coordinates"][i] + fair_bits
    rates = core["rates"] + [Fraction(1, 2)] * half_dimension
    if cube_matrix(rates, coordinates) != matrix:
        raise ValueError(
            "the recovered full product kernel does not reconstruct the input matrix"
        )
    return {
        "dimension": core["dimension"] + half_dimension,
        "nonhalf_dimension": core["dimension"],
        "half_dimension": half_dimension,
        "half_class_size": class_size,
        "base": base,
        "base_class": base_class,
        "row_classes": classes,
        "neighbors": [classes[i][0] for i in core["neighbors"]],
        "rates": rates,
        "coordinates": coordinates,
        "fair_coordinate_labels": "arbitrary within each equal-row class",
        "exact_reconstruction": True,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text(), parse_float=str)
    try:
        result = recover(data["transition"], data.get("base", 0))
    except (ValueError, KeyError, ZeroDivisionError) as error:
        print(json.dumps({"accepted": False, "reason": str(error)}, indent=2))
        raise SystemExit(1)
    result["accepted"] = True
    result["rates"] = list(map(str, result["rates"]))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
