#!/usr/bin/env python3
"""Compose a connected forest into one gene tree, with a checkable join certificate.

Input JSON: {"forest": [TREE, ...]}, where a TREE is a string or a two-item list.
Output: joined tree, order, witness species, multiplicities, and constant offset.
No tree search or reconciliation optimization is performed.
"""
from __future__ import annotations
import argparse
from collections import Counter, defaultdict, deque
import json
from pathlib import Path


def parse(t):
    if isinstance(t, str):
        return t
    if isinstance(t, (list, tuple)) and len(t) == 2:
        return parse(t[0]), parse(t[1])
    raise ValueError("a tree is a species string or a pair of trees")


def labels(t):
    stack = [t]
    result = []
    while stack:
        x = stack.pop()
        if isinstance(x, str):
            result.append(x)
        else:
            stack.extend(reversed(x))
    return result


def compose(forest):
    """BFS in the tree--species incidence graph, then successively join trees.

    Every emitted witness belongs both to the next tree and to the current
    aggregate. Different input trees may use different shared witnesses.
    """
    forest = [parse(t) for t in forest]
    if not forest:
        raise ValueError("the forest must be nonempty")
    supports = [set(labels(t)) for t in forest]
    incidence = defaultdict(list)
    for i, support in enumerate(supports):
        for a in sorted(support):
            incidence[a].append(i)
    queue = deque([0])
    seen = {0}
    used_species = set()
    order = [0]
    witnesses = []
    while queue:
        i = queue.popleft()
        for a in sorted(supports[i]):
            if a in used_species:
                continue
            used_species.add(a)
            for j in incidence[a]:
                if j not in seen:
                    seen.add(j)
                    queue.append(j)
                    order.append(j)
                    witnesses.append(a)
    if len(order) != len(forest):
        raise ValueError("the species-overlap graph is disconnected")
    joined = forest[order[0]]
    aggregate = set(supports[order[0]])
    for j, a in zip(order[1:], witnesses):
        assert a in aggregate and a in supports[j]
        joined = joined, forest[j]
        aggregate.update(supports[j])
    multiplicities = Counter(labels(joined))
    return {
        "joined": joined,
        "order": order,
        "witness_species": witnesses,
        "offset": len(forest) - 1,
        "multiplicities": dict(sorted(multiplicities.items())),
        "input_leaves": sum(len(labels(t)) for t in forest),
        "output_leaves": len(labels(joined)),
    }


def species_paths(species):
    result = {}
    stack = [(parse(species), ())]
    while stack:
        t, p = stack.pop()
        if isinstance(t, str):
            if t in result:
                raise ValueError("species-tree labels must be unique")
            result[t] = p
        else:
            stack.extend([(t[1], p + (1,)), (t[0], p + (0,))])
    return result


def path_score(gene, species):
    """Direct root-address LCA score; used by the small CLI example only."""
    loc = species_paths(species)
    def visit(t):
        if isinstance(t, str):
            return loc[t], 0
        lp, lc = visit(t[0])
        rp, rc = visit(t[1])
        k = 0
        while k < min(len(lp), len(rp)) and lp[k] == rp[k]:
            k += 1
        p = lp[:k]
        return p, lc + rc + int(p == lp or p == rp)
    return visit(parse(gene))[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    out = compose(data["forest"])
    if "species" in data:
        out["forest_cost"] = sum(path_score(t, data["species"]) for t in data["forest"])
        out["joined_cost"] = path_score(out["joined"], data["species"])
        assert out["joined_cost"] == out["forest_cost"] + out["offset"]
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
