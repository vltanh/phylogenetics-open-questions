#!/usr/bin/env python3
"""Exact finite checks of the reduction and its positive binary tree witnesses.

This is an independent, standard-library-only check, not a Lean kernel check.
Every graph through the requested order is checked against every deletion set.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import time


@dataclass(frozen=True)
class Tree:
    height: Fraction
    label: int | None = None
    children: tuple["Tree", "Tree"] | None = None


def leaf(label: int) -> Tree:
    return Tree(Fraction(0), label)


def join(height_twice: int, left: Tree, right: Tree) -> Tree:
    height = Fraction(height_twice, 2)
    assert height > left.height and height > right.height
    return Tree(height, children=(left, right))


def cover_tree(n: int, cover: int) -> Tree:
    groups = []
    for i in range(n):
        wi = leaf(2 * i + 1)
        groups.append(wi if (cover >> i) & 1 else join(4 * n, leaf(2 * i), wi))
    tree = groups[0]
    for j in range(1, n):
        tree = join(4 * n + j + 1, tree, groups[j])
    return tree


def tree_distances(tree: Tree) -> tuple[dict[tuple[int, int], Fraction], set[int]]:
    """Compute lengths by adding actual positive arcs along root-to-leaf paths."""
    paths: dict[int, list[tuple[int, Fraction]]] = {}
    serial = 0
    branch_count = 0

    def visit(node: Tree, path: list[tuple[int, Fraction]], depth: Fraction) -> None:
        nonlocal serial, branch_count
        serial += 1
        path = path + [(serial, depth)]
        if node.children is None:
            assert node.height == 0 and node.label is not None
            assert node.label not in paths
            paths[node.label] = path
            assert depth == tree.height
            return
        branch_count += 1
        assert node.label is None and len(node.children) == 2
        for child in node.children:
            edge = node.height - child.height
            assert edge > 0
            visit(child, path, depth + edge)

    visit(tree, [], Fraction(0))
    assert branch_count == len(paths) - 1
    out = {}
    for a, b in combinations(paths, 2):
        common_depth = Fraction(0)
        for va, vb in zip(paths[a], paths[b]):
            if va[0] != vb[0]:
                break
            assert va[1] == vb[1]
            common_depth = va[1]
        # Lengths along the two disjoint downward branches at their LCA.
        out[min(a, b), max(a, b)] = (
            paths[a][-1][1] - common_depth + paths[b][-1][1] - common_depth
        )
    return out, set(paths)


def matrix(n: int, edges: set[tuple[int, int]]) -> list[list[int]]:
    d = [[0] * (2 * n) for _ in range(2 * n)]
    for x, y in combinations(range(2 * n), 2):
        i, j = x // 2, y // 2
        val = 4 * n if i == j else 4 * n + max(i, j) + 1
        if x % 2 == 0 and y % 2 == 0 and (min(i, j), max(i, j)) in edges:
            val -= 1
        d[x][y] = d[y][x] = val
    return d


def projected_cover(n: int, deleted: int) -> int:
    return sum(1 << i for i in range(n) if (deleted >> (2 * i)) & 3)


def is_cover(cover: int, edges: set[tuple[int, int]]) -> bool:
    return all((cover & ((1 << i) | (1 << j))) != 0 for i, j in edges)


def check(max_n: int) -> dict:
    started = time.monotonic()
    totals = {"graphs": 0, "deletion_sets": 0, "cover_tree_witnesses": 0,
              "ultrametric_deletion_sets": 0, "binary_deletion_sets": 0}
    by_order = []
    for n in range(2, max_n + 1):
        possible_edges = list(combinations(range(n), 2))
        order_graphs = 0
        for edge_bits in range(1 << len(possible_edges)):
            edges = {e for p, e in enumerate(possible_edges) if (edge_bits >> p) & 1}
            d = matrix(n, edges)
            for x, y in combinations(range(2 * n), 2):
                assert 4 * n <= d[x][y] <= 5 * n
                assert d[x][y] == d[y][x]
            bad_ultra = []
            bad_binary = []
            for a, b, c in combinations(range(2 * n), 3):
                values = sorted((d[a][b], d[a][c], d[b][c]))
                assert values[2] < values[0] + values[1]
                mask = (1 << a) | (1 << b) | (1 << c)
                if values[1] != values[2]:
                    bad_ultra.append(mask)
                if not values[0] < values[1] == values[2]:
                    bad_binary.append(mask)
            assert bool(bad_ultra) == bool(edges)

            covers = [c for c in range(1 << n) if is_cover(c, edges)]
            tau = min(c.bit_count() for c in covers)
            for cover in covers:
                deleted = sum(1 << (2 * i) for i in range(n) if (cover >> i) & 1)
                assert deleted.bit_count() == cover.bit_count()
                distances, labels = tree_distances(cover_tree(n, cover))
                expected = {x for x in range(2 * n) if not ((deleted >> x) & 1)}
                assert labels == expected
                assert all(length == d[a][b] for (a, b), length in distances.items())
                totals["cover_tree_witnesses"] += 1

            ultra_opt = binary_opt = 2 * n
            all_taxa = (1 << (2 * n)) - 1
            for deleted in range(1 << (2 * n)):
                remaining = all_taxa ^ deleted
                ultra = all((remaining & t) != t for t in bad_ultra)
                binary = all((remaining & t) != t for t in bad_binary)
                assert not binary or ultra
                if ultra:
                    cover = projected_cover(n, deleted)
                    assert cover.bit_count() <= deleted.bit_count()
                    assert is_cover(cover, edges)
                    ultra_opt = min(ultra_opt, deleted.bit_count())
                    totals["ultrametric_deletion_sets"] += 1
                if binary:
                    binary_opt = min(binary_opt, deleted.bit_count())
                    totals["binary_deletion_sets"] += 1
                totals["deletion_sets"] += 1
            assert ultra_opt == binary_opt == tau
            assert 2 * n - binary_opt == n + (n - tau)
            order_graphs += 1
            totals["graphs"] += 1
        by_order.append({"vertices": n, "graphs": order_graphs, "status": "passed"})
        print(f"n={n}: all {order_graphs} graphs and all taxon deletion sets passed", flush=True)
    return {
        "status": "passed",
        "method": "exact exhaustive Python arithmetic and explicit positive binary trees",
        "max_graph_order": max_n,
        "by_order": by_order,
        "totals": totals,
        "checks": [
            "integer off-diagonal distances in [4n,5n]",
            "strict ordinary triangle inequalities",
            "full matrix ultrametric exactly when graph is edgeless",
            "every ultrametric deletion set projects to a no-larger vertex cover",
            "every vertex cover constructs a positive binary equidistant tree",
            "actual sums of positive tree arc lengths equal every retained matrix entry",
            "optimal ultrametric and positive binary deletion costs both equal vertex cover",
            "maximum retained taxa equals n plus maximum independent-set size",
        ],
        "lean_compilation": "not run",
        "elapsed_seconds": round(time.monotonic() - started, 3),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=5)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("results.json"))
    args = parser.parse_args()
    if not 2 <= args.max_n <= 6:
        parser.error("--max-n must be between 2 and 6 (6 is substantially more expensive)")
    result = check(args.max_n)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result["totals"], sort_keys=True))


if __name__ == "__main__":
    main()
