#!/usr/bin/env python3
"""Recover a planted compatible family by observed state-pair richness.

Input JSON: {"states": r, "columns": [[state, ...], ...]}.
Output never certifies joint multistate compatibility from pairwise tests alone.
The theorem supplies joint compatibility through its planted-signal assumption.
"""

from __future__ import annotations

import argparse
import json
from fractions import Fraction
from math import comb
from pathlib import Path


def sparse_pair(first: list[int], second: list[int], states: int) -> bool:
    """Stop as soon as the number of realized pairs exceeds 2*r-1."""
    seen: set[tuple[int, int]] = set()
    for left, right in zip(first, second, strict=True):
        seen.add((left, right))
        if len(seen) > 2 * states - 1:
            return False
    return True


def degree_recovery(adjacency: list[set[int]]) -> dict:
    """The h-index of degree+1 identifies the unknown planted family size."""
    count = len(adjacency)
    order = sorted(range(count), key=lambda vertex: (-len(adjacency[vertex]), vertex))
    height = max((rank for rank, vertex in enumerate(order, 1)
                  if len(adjacency[vertex]) >= rank - 1), default=0)
    chosen = {vertex for vertex in range(count) if len(adjacency[vertex]) >= height - 1}
    outside = set(range(count)) - chosen
    clique = all(chosen - {vertex} <= adjacency[vertex] for vertex in chosen)
    gap = all(len(adjacency[vertex]) + 2 <= len(chosen) for vertex in outside)
    certificate = bool(chosen) and len(chosen) == height and clique and gap
    return {
        "selected_columns": sorted(chosen),
        "estimated_signal_count": height,
        "degrees": [len(neighbours) for neighbours in adjacency],
        "unique_maximum_sparse_clique_verified": certificate,
        "joint_compatibility_verified": False,
        "interpretation": (
            "The selected family is the unique maximum clique of the sparse-pair graph. "
            "Under the paper's planted-compatible-signal model and separation event, "
            "it is exactly the signal family and the unique maximum compatible family."
            if certificate else
            "The deterministic separation certificate failed; no recovery guarantee is asserted."
        ),
    }


def recover(columns: list[list[int]], states: int) -> dict:
    if states < 2:
        raise ValueError("states must be at least two")
    if not columns:
        raise ValueError("at least one character column is required")
    taxa = len(columns[0])
    if any(len(column) != taxa for column in columns):
        raise ValueError("all columns must have the same number of taxa")
    if any(type(state) is not int or not 0 <= state < states
           for column in columns for state in column):
        raise ValueError("states must be integers between zero and states-1")
    adjacency = [set() for _ in columns]
    for first in range(len(columns)):
        for second in range(first):
            if sparse_pair(columns[first], columns[second], states):
                adjacency[first].add(second)
                adjacency[second].add(first)
    result = degree_recovery(adjacency)
    result.update({"states": states, "taxa": taxa, "columns": len(columns)})
    return result


def failure_bound(states: int, taxa: int, minimum_anchor_block: int, noise_columns: int) -> Fraction:
    """Exact rational union bound; two distinct signal column indices are assumed."""
    r, n, m, noise = states, taxa, minimum_anchor_block, noise_columns
    if r < 2 or min(n, m, noise) < 0 or r * m > n:
        raise ValueError("require r>=2, n,m,M>=0, and r*m<=n")
    covers = comb(r * r, 2 * r - 1)
    anchor = covers * Fraction(2 ** (r - 1), r ** r) ** m
    pair = covers * Fraction(2 * r - 1, r * r) ** n
    return 2 * noise * anchor + comb(noise, 2) * pair


def occupancy_count(alphabet: int, taxa: int, maximum_support: int) -> int:
    """Count words with at most maximum_support letters by an integer recurrence."""
    ways = [0] * (alphabet + 1)
    ways[0] = 1
    for _ in range(taxa):
        next_ways = [0] * (alphabet + 1)
        for used, number in enumerate(ways):
            next_ways[used] += used * number
            if used < alphabet:
                next_ways[used + 1] += (alphabet - used) * number
        ways = next_ways
    return sum(ways[: min(maximum_support, alphabet) + 1])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON character alignment")
    parser.add_argument("--output", type=Path, help="write JSON result here")
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    result = recover(data["columns"], data["states"])
    rendered = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(rendered)
    else:
        print(rendered, end="")


if __name__ == "__main__":
    main()
