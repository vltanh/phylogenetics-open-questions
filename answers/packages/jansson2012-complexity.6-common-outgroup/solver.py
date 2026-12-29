"""Construct a rooted supertree from a JSON triplet set.

The default solves a common-outgroup instance exactly. Use --build for
the general BUILD algorithm with lower bounds for both objectives.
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
    """Quote a Newick label and escape embedded apostrophes."""
    return "'" + label.replace("'", "''") + "'"


def parse(data: Any, *, common: bool) -> list[tuple[str, str, str]]:
    if not isinstance(data, dict) or "triplets" not in data:
        raise ValueError("the JSON object must contain triplets")
    triples = data.get("triplets")
    if not isinstance(triples, list) or not triples:
        raise ValueError("triplets must be a nonempty list")
    outgroup = data.get("outgroup")
    if "outgroup" in data and (not isinstance(outgroup, str) or not outgroup):
        raise ValueError("outgroup must be a nonempty string when supplied")
    unique = {}
    for number, triple in enumerate(triples, 1):
        if (
            not isinstance(triple, list)
            or len(triple) != 3
            or any(not isinstance(x, str) or not x for x in triple)
        ):
            raise ValueError(f"triplet {number} must contain three nonempty strings")
        x, y, z = triple
        if len({x, y, z}) != 3:
            raise ValueError(f"triplet {number} repeats a taxon")
        if common and outgroup is None:
            outgroup = z
        if outgroup is not None and z != outgroup:
            raise ValueError(f"triplet {number} has a different outgroup")
        unique.setdefault((frozenset((x, y)), z), (x, y, z))
    return list(unique.values())


def components(adjacency: dict[str, list[str]]) -> list[list[str]]:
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
    return components


def solve(data: Any) -> dict[str, Any]:
    edges = parse(data, common=True)
    outgroup = edges[0][2]
    adjacency: dict[str, list[str]] = {}
    for x, y, _ in edges:
        adjacency.setdefault(x, []).append(y)
        adjacency.setdefault(y, []).append(x)
    blocks = components(adjacency)
    leaves = list(adjacency)
    m = len(leaves)
    n = m + 1
    optimum = comb(m, 2)
    build = sum(comb(len(block), 2) * (n - len(block)) for block in blocks)

    def star(block):
        return "(" + ",".join(map(quote_taxon, block)) + ")"

    optimal_newick = "(" + quote_taxon(outgroup) + "," + star(leaves) + ");"
    build_newick = (
        "("
        + quote_taxon(outgroup)
        + ","
        + ",".join(star(block) for block in blocks)
        + ");"
    )
    return {
        "problem": "common-outgroup MinIS",
        "outgroup": outgroup,
        "leaf_count": n,
        "ingroup_count": m,
        "unique_input_triplets": len(edges),
        "duplicate_input_triplets_removed": len(data["triplets"]) - len(edges),
        "optimal_total_triplets": optimum,
        "optimal_additional_triplets": optimum - len(edges),
        "optimal_newick": optimal_newick,
        "build_total_triplets": build,
        "build_additional_triplets": build - len(edges),
        "build_component_sizes": list(map(len, blocks)),
        "build_newick": build_newick,
    }


def build(data: Any) -> dict[str, Any]:
    """Traverse the nontrivial Aho components and count triples at their lowest common ancestor."""
    triples = parse(data, common=False)
    leaves = list(dict.fromkeys(x for t in triples for x in t))
    n = len(leaves)
    total = 0
    output = []
    stack = [(leaves, triples)]
    while stack:
        item = stack.pop()
        if isinstance(item, str):
            output.append(item)
            continue
        taxa, required = item
        if len(taxa) == 1:
            output.append(quote_taxon(taxa[0]))
            continue
        graph = {taxon: [] for taxon in taxa}
        for x, y, _ in required:
            graph[x].append(y)
            graph[y].append(x)
        groups = components(graph)
        if len(groups) == 1:
            raise ValueError(
                "incompatible triplets give a connected restricted pair graph"
            )
        index = {x: i for i, part in enumerate(groups) for x in part}
        local = [[] for _ in groups]
        for x, y, z in required:
            if index[x] == index[z]:
                local[index[x]].append((x, y, z))
        total += sum(comb(len(part), 2) * (len(taxa) - len(part)) for part in groups)
        output.append("(")
        stack.append(")")
        for i in reversed(range(len(groups))):
            stack.append((groups[i], local[i]))
            if i:
                stack.append(",")
    extra = total - len(triples)
    d = (n - 1) * (n - 2)
    z = (n // 2) * ((n - 1) // 2) * max(n - 5, 0)
    e = max(2, n - 3)
    lower = max(
        (2 * extra + e - 1) // e, (d * total + d + z - 1) // (d + z) - len(triples)
    )
    return {
        "problem": "rooted triplet supertree",
        "leaf_count": n,
        "unique_input_triplets": len(triples),
        "duplicate_input_triplets_removed": len(data["triplets"]) - len(triples),
        "build_newick": "".join(output) + ";",
        "build_total_triplets": total,
        "build_additional_triplets": extra,
        "optimal_additional_lower_bound": lower,
        "optimal_total_lower_bound": lower + len(triples),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "input", nargs="?", type=Path, help="JSON file, default standard input"
    )
    parser.add_argument(
        "--build",
        action="store_true",
        help="use BUILD on arbitrary compatible triplet sets",
    )
    args = parser.parse_args()
    try:
        if args.input is None:
            data = json.load(sys.stdin)
        else:
            with args.input.open(encoding="utf-8") as handle:
                data = json.load(handle)
        result = build(data) if args.build else solve(data)
    except (ValueError, OSError) as error:
        print(f"error: {error}", file=sys.stderr)
        return 2
    json.dump(result, sys.stdout, ensure_ascii=False, indent=2)
    print()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
