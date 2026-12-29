"""Exact witness transformations and reference search over all row assignments."""

import json
import sys
from collections import deque
from itertools import product


def validate(matrix, weights, ploidy, alphabet):
    if type(ploidy) is not int or ploidy < 1 or not alphabet or None in alphabet:
        raise ValueError(
            "Positive ploidy and a nonempty observed alphabet are required"
        )
    if not isinstance(alphabet, (tuple, list)) or not all(
        type(x) in (str, int, bool) for x in alphabet
    ):
        raise ValueError("Use a list of string, integer or Boolean alleles")
    if len(set(alphabet)) != len(alphabet):
        raise ValueError("Alleles must be distinct")
    if not isinstance(matrix, (tuple, list)) or any(
        not isinstance(row, (tuple, list)) for row in matrix
    ):
        raise ValueError("Expected a rectangular matrix")
    width = len(matrix[0]) if matrix else 0
    if any(len(row) != width for row in matrix):
        raise ValueError("Ragged matrix")
    if not isinstance(weights, (tuple, list)) or any(
        not isinstance(row, (tuple, list)) for row in weights
    ):
        raise ValueError("Expected rectangular weights")
    if len(weights) != len(matrix) or any(len(row) != width for row in weights):
        raise ValueError("Weights must have the matrix shape")
    if any(type(w) is not int or w < 0 for row in weights for w in row):
        raise ValueError("Weights must be nonnegative integers")
    if any(
        x is not None and not any(type(x) is type(a) and x == a for a in alphabet)
        for row in matrix
        for x in row
    ):
        raise ValueError("Observed value outside the alphabet")


def cost(matrix, changed, weights):
    return sum(
        weights[r][c]
        for r, row in enumerate(matrix)
        for c, value in enumerate(row)
        if value != changed[r][c]
    )


def fits(matrix, side, haplotypes):
    return all(
        value is None or value == haplotypes[side[r]][c]
        for r, row in enumerate(matrix)
        for c, value in enumerate(row)
    )


def erase(matrix, mask):
    return [
        [None if mask[r][c] else x for c, x in enumerate(row)]
        for r, row in enumerate(matrix)
    ]


def repair(matrix, side, haplotypes):
    return [
        [None if x is None else haplotypes[side[r]][c] for c, x in enumerate(row)]
        for r, row in enumerate(matrix)
    ]


def check_witness_shape(matrix, edits, side, haplotypes):
    width = len(matrix[0]) if matrix else 0
    if (
        len(edits) != len(matrix)
        or any(len(row) != width for row in edits)
        or len(side) != len(matrix)
        or any(type(p) is not int or p < 0 or p >= len(haplotypes) for p in side)
        or not haplotypes
        or any(len(row) != width or None in row for row in haplotypes)
    ):
        raise ValueError("Malformed assembly or edit matrix")


def removal_to_correction(matrix, mask, side, haplotypes):
    check_witness_shape(matrix, mask, side, haplotypes)
    if any(type(x) is not bool for row in mask for x in row):
        raise ValueError("Expected a Boolean mask")
    erased = erase(matrix, mask)
    if not fits(erased, side, haplotypes):
        raise ValueError("The supplied erasure assembly is infeasible")
    return repair(matrix, side, haplotypes)


def correction_to_removal(matrix, corrected, side, haplotypes):
    check_witness_shape(matrix, corrected, side, haplotypes)
    if any(
        (x is None) != (corrected[r][c] is None)
        for r, row in enumerate(matrix)
        for c, x in enumerate(row)
    ):
        raise ValueError("Correction changes the observed support")
    if not fits(corrected, side, haplotypes):
        raise ValueError("The supplied correction assembly is infeasible")
    mask = [
        [x != corrected[r][c] for c, x in enumerate(row)]
        for r, row in enumerate(matrix)
    ]
    return mask, erase(matrix, mask)


def fragment_graph(matrix):
    """Protected row anchors and observed cells form the fragment graph."""
    graph = {("row", r): set() for r in range(len(matrix))}
    for r, row in enumerate(matrix):
        for c, value in enumerate(row):
            if value is None:
                continue
            u = ("cell", r, c)
            anchor = ("row", r)
            graph[u] = {anchor}
            graph[anchor].add(u)
            for s in range(r):
                if matrix[s][c] is not None and matrix[s][c] != value:
                    v = ("cell", s, c)
                    graph[u].add(v)
                    graph[v].add(u)
    return graph


def two_color(graph):
    color = {}
    for start in graph:
        if start in color:
            continue
        color[start] = 0
        queue = deque([start])
        while queue:
            u = queue.popleft()
            for v in graph[u]:
                if v not in color:
                    color[v] = 1 - color[u]
                    queue.append(v)
                elif color[v] == color[u]:
                    return None
    return color


def assembly_from_graph(matrix):
    color = two_color(fragment_graph(matrix))
    if color is None:
        return None
    side = [color[("row", r)] for r in range(len(matrix))]
    width = len(matrix[0]) if matrix else 0
    haplotypes = [[0] * width for _ in range(2)]
    for r, row in enumerate(matrix):
        for c, value in enumerate(row):
            if value is not None:
                haplotypes[side[r]][c] = value
    assert fits(matrix, side, haplotypes)
    return side, haplotypes


def solve(matrix, weights=None, ploidy=2, alphabet=(0, 1)):
    if not isinstance(matrix, (tuple, list)) or any(
        not isinstance(row, (tuple, list)) for row in matrix
    ):
        raise ValueError("Expected a rectangular matrix")
    width = len(matrix[0]) if matrix else 0
    weights = weights if weights is not None else [[1] * width for _ in matrix]
    validate(matrix, weights, ploidy, alphabet)
    best = None
    for side in product(range(ploidy), repeat=len(matrix)):
        haplotypes = []
        for group in range(ploidy):
            hap = []
            for c in range(width):
                saved = {allele: 0 for allele in alphabet}
                for r, row in enumerate(matrix):
                    if side[r] == group and row[c] is not None:
                        saved[row[c]] += weights[r][c]
                hap.append(max(alphabet, key=saved.get))
            haplotypes.append(hap)
        corrected = repair(matrix, side, haplotypes)
        value = cost(matrix, corrected, weights)
        if best is None or value < best["cost"]:
            mask, erased = correction_to_removal(matrix, corrected, side, haplotypes)
            best = {
                "cost": value,
                "side": list(side),
                "haplotypes": haplotypes,
                "corrected": corrected,
                "mask": mask,
                "erased": erased,
            }
    return best


if __name__ == "__main__":
    data = json.load(sys.stdin)
    print(
        json.dumps(
            solve(
                data["matrix"],
                data.get("weights"),
                data.get("ploidy", 2),
                data.get("alphabet", [0, 1]),
            ),
            indent=2,
        )
    )
