#!/usr/bin/env python3
"""Independent exact checks of the combinatorics and executable recovery rule."""

from __future__ import annotations

import importlib.util
import itertools
import json
from collections import Counter
from fractions import Fraction
from math import comb, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("recover", ROOT / "src" / "recover.py")
recover = importlib.util.module_from_spec(spec)
spec.loader.exec_module(recover)


def is_forest(edges: tuple[tuple[int, int], ...], rows: int, columns: int) -> bool:
    parent = list(range(rows + columns))

    def root(vertex: int) -> int:
        while parent[vertex] != vertex:
            vertex = parent[vertex]
        return vertex

    for left, right in edges:
        first, second = root(left), root(rows + right)
        if first == second:
            return False
        parent[first] = second
    return True


def surjections(n: int, q: int) -> int:
    return sum((-1) ** i * comb(q, i) * (q - i) ** n for i in range(q + 1))


def check_occupancy() -> dict:
    words_checked = 0
    for alphabet in range(1, 6):
        for taxa in range(0, 7):
            counts = Counter(len(set(word)) for word in itertools.product(range(alphabet), repeat=taxa))
            words_checked += alphabet ** taxa
            for cutoff in range(alphabet + 1):
                exact = sum(counts[used] for used in range(cutoff + 1))
                formula = sum(comb(alphabet, used) * surjections(taxa, used)
                              for used in range(cutoff + 1))
                assert exact == formula == recover.occupancy_count(alphabet, taxa, cutoff)
                if cutoff:
                    assert cutoff ** taxa <= exact <= comb(alphabet, cutoff) * cutoff ** taxa
    return {"words_enumerated": words_checked, "alphabets": [1, 5], "taxa": [0, 6]}


def check_boards() -> dict:
    forest_count = {}
    board_checks = 0
    for states in range(2, 5):
        cells = list(itertools.product(range(states), repeat=2))
        forests = 0
        for mask in range(1 << len(cells)):
            edges = tuple(cells[index] for index in range(len(cells)) if mask & (1 << index))
            degrees = [sum(left == row for left, _ in edges) for row in range(states)]
            if is_forest(edges, states, states):
                forests += 1
                assert len(edges) <= 2 * states - 1
            if len(edges) <= 2 * states - 1 and all(degrees):
                assert prod(degrees) <= 2 ** (states - 1)
            board_checks += 1
        forest_count[str(states)] = forests
    return {"boards_enumerated": board_checks, "forest_counts": forest_count}


def check_anchors() -> dict:
    checked = 0
    for states, taxa, smallest in [(2, 4, 1), (2, 6, 2), (3, 6, 1), (3, 7, 1)]:
        for counts in itertools.product(range(smallest, taxa + 1), repeat=states):
            if sum(counts) != taxa:
                continue
            signal = [row for row, number in enumerate(counts) for _ in range(number)]
            actual = sum(recover.sparse_pair(signal, list(noise), states)
                         for noise in itertools.product(range(states), repeat=taxa))
            bound = comb(states ** 2, 2 * states - 1) * Fraction(2 ** (states - 1), states ** states) ** smallest
            assert Fraction(actual, states ** taxa) <= bound
            checked += 1
    return {"class_size_vectors_checked": checked}


def check_graphs() -> dict:
    cases = 0
    # Enumerate every permitted signal/noise cross graph. Noise vertices are independent.
    for signals in range(2, 6):
        for noise in range(0, 5):
            allowed = [set(subset) for size in range(signals - 1)
                       for subset in itertools.combinations(range(signals), size)]
            # The largest product would be expensive and adds no new boundary case.
            if len(allowed) ** noise > 150000:
                continue
            for neighbour_sets in itertools.product(allowed, repeat=noise):
                total = signals + noise
                adjacency = [set(range(signals)) - {v} if v < signals else set()
                             for v in range(total)]
                for offset, neighbours in enumerate(neighbour_sets):
                    vertex = signals + offset
                    for neighbour in neighbours:
                        adjacency[vertex].add(neighbour)
                        adjacency[neighbour].add(vertex)
                result = recover.degree_recovery(adjacency)
                assert result["selected_columns"] == list(range(signals))
                assert result["estimated_signal_count"] == signals
                assert result["unique_maximum_sparse_clique_verified"]
                # Independently enumerate every candidate clique for smaller graphs.
                if total <= 7:
                    maximum = []
                    for mask in range(1 << total):
                        subset = {v for v in range(total) if mask & (1 << v)}
                        if len(subset) >= signals and all(subset - {v} <= adjacency[v] for v in subset):
                            maximum.append(subset)
                    assert maximum == [set(range(signals))]
                cases += 1
    # A pairwise-incompatible three-state collection can pass a sparse threshold;
    # the executable must never label its output jointly compatible.
    sample = recover.recover([[0, 0, 1, 1, 2, 2], [0, 1, 0, 1, 2, 2]], 3)
    assert not sample["joint_compatibility_verified"]
    return {"separated_graphs_checked": cases}


def main() -> None:
    report = {
        "status": "passed",
        "arithmetic": "exact Python integers and Fraction; no floating-point tests",
        "occupancy": check_occupancy(),
        "boards": check_boards(),
        "anchors": check_anchors(),
        "recovery": check_graphs(),
        "scope": "Finite independent checks, not a proof of the universal theorems or Lean elaboration.",
    }
    target = ROOT / "checks" / "results.json"
    target.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
