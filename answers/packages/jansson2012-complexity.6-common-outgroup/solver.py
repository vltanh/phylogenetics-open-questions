#!/usr/bin/env python3
"""Solve set-valued common-outgroup MinIS exactly, using only the standard library.

Input: {"triplets": [["a", "b", "z"], ...], "outgroup": "z" (optional)}.
The first two entries are unordered. Repetitions are removed, rather than weighted.
The leaf set is exactly the union of the triplets. See README.md for the theorem.
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import deque
from math import comb
from pathlib import Path
from typing import Any


def quote_taxon(label: str) -> str:
    """Newick's single-quoted label syntax, including escaped apostrophes."""
    return "'" + label.replace("'", "''") + "'"


def solve(data: Any) -> dict[str, Any]:
    if not isinstance(data, dict):
        raise ValueError("the JSON input must be an object")
    triples = data.get("triplets")
    if not isinstance(triples, list) or not triples:
        raise ValueError("triplets must be a nonempty list")
    outgroup = data.get("outgroup")
    if outgroup is not None and (not isinstance(outgroup, str) or not outgroup):
        raise ValueError("outgroup must be a nonempty string when supplied")
    adjacency: dict[str, list[str]] = {}
    edges: set[frozenset[str]] = set()
    for number, triple in enumerate(triples, 1):
        if (not isinstance(triple, list) or len(triple) != 3
                or any(not isinstance(x, str) or not x for x in triple)):
            raise ValueError(f"triplet {number} must contain three nonempty strings")
        x, y, z = triple
        if len({x, y, z}) != 3:
            raise ValueError(f"triplet {number} repeats a taxon")
        if outgroup is None:
            outgroup = z
        if z != outgroup:
            raise ValueError(f"triplet {number} has a different outgroup")
        edge = frozenset((x, y))
        if edge not in edges:
            edges.add(edge)
            adjacency.setdefault(x, []).append(y)
            adjacency.setdefault(y, []).append(x)
    # Insertion order makes output reproducible without an O(n log n) sort.
    leaves = list(adjacency)
    unseen = set(leaves)
    components: list[list[str]] = []
    for start in leaves:
        if start not in unseen:
            continue
        unseen.remove(start)
        queue = deque([start])
        component: list[str] = []
        while queue:
            x = queue.popleft()
            component.append(x)
            for y in adjacency[x]:
                if y in unseen:
                    unseen.remove(y)
                    queue.append(y)
        components.append(component)
    m = len(leaves)
    n = m + 1
    optimum = comb(m, 2)
    build = sum(comb(len(block), 2) * (n - len(block)) for block in components)
    assert outgroup is not None
    star = lambda block: "(" + ",".join(map(quote_taxon, block)) + ")"
    optimal_newick = "(" + quote_taxon(outgroup) + "," + star(leaves) + ");"
    build_newick = "(" + quote_taxon(outgroup) + "," + ",".join(
        star(block) for block in components) + ");"
    return {
        "problem": "common-outgroup MinIS",
        "outgroup": outgroup,
        "leaf_count": n,
        "ingroup_count": m,
        "unique_input_triplets": len(edges),
        "duplicate_input_triplets_removed": len(triples) - len(edges),
        "optimal_total_triplets": optimum,
        "optimal_additional_triplets": optimum - len(edges),
        "optimal_newick": optimal_newick,
        "build_total_triplets": build,
        "build_additional_triplets": build - len(edges),
        "build_component_sizes": list(map(len, components)),
        "build_newick": build_newick,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", type=Path,
                        help="JSON file; omit to read standard input")
    args = parser.parse_args()
    try:
        if args.input is None:
            data = json.load(sys.stdin)
        else:
            with args.input.open(encoding="utf-8") as handle:
                data = json.load(handle)
        result = solve(data)
    except (ValueError, OSError) as error:
        print(f"error: {error}", file=sys.stderr)
        return 2
    json.dump(result, sys.stdout, ensure_ascii=False, indent=2)
    print()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
